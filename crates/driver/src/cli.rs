// SPDX-License-Identifier: Apache-2.0
//! The commands of `silicon` and their exit codes (spec section 6.4.2).

use std::fmt;
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use backend_circt::{
    ToolError, design_verilog, lower, memory_configs, models_verilog, verilog_names,
};
use clap::{Args, Parser, Subcommand};
use core_ir::check::check;
use core_ir::diag::Diagnostic;
use core_ir::interp::Sim;
use core_ir::prune::prune;
use core_ir::text::{canonicalize, parse, print};
use core_ir::vectors::{parse_input, print_output};
use core_ir::{ast, typed};
use package::Member;
use parse::ast::Pos;

use crate::discover;
use crate::validate::{Elaborated, Verdict, certify, validate, validate_elaboration};

#[derive(Parser)]
#[command(
    name = "silicon",
    about = "The Silicon compiler: check, elaborate, simulate, and build a hardware design"
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Command,
}

/// The option of the commands that emit from the core IR.
#[derive(Args)]
pub struct Validation {
    /// Skip the check by the Lean `silicon-check`. Without this flag, the variable
    /// `SILICON_CHECK` names the checker, else the search path finds `silicon-check`.
    #[arg(long)]
    no_validate: bool,
}

#[derive(Subcommand)]
pub enum Command {
    /// Check a core IR file: print `ok` or the first error.
    Check { file: PathBuf },
    /// Print the canonical text of a checked core IR file.
    Fmt { file: PathBuf },
    /// Read `in=` lines from stdin and print one `out=` line for each. The file is a core IR
    /// file. With `--top`, it is a Silicon source file, and the lines are source vectors. A
    /// design with an extern has no simulation: the command prints `E014`.
    Run {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection of a source file: a module name, then literal arguments in
        /// parentheses. A module with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: Option<String>,
    },
    /// Print the MLIR of a checked core IR file, with each memory as an extern.
    Lower {
        #[command(flatten)]
        validation: Validation,
        file: PathBuf,
    },
    /// Print the canonical serialization of a static expression in the file scope of a
    /// Silicon source file, or the first error.
    Eval {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The expression, in source syntax.
        #[arg(allow_hyphen_values = true)]
        expr: String,
    },
    /// Print the canonical core IR of a Silicon source file, or the first error.
    Elab {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
    },
    /// Print the records of `diagnostic` of a Silicon source file, one line each, then the first
    /// error if any.
    Observe {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
    },
    /// Print the name map of a Silicon source file, one line for each emitted module and each
    /// extern, or the first error.
    Names {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
    },
    /// Print the attachment of the top of a Silicon source file in one line, no output for a top
    /// without an attachment, or the first error.
    Contract {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
    },
    /// Print the binding schema of the top of a Silicon source file, or the first error. With
    /// `--lean`, print the text of the actual module instead.
    Schema {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
        /// Print the text of the actual module, the Lean module of the design of the top.
        #[arg(long)]
        lean: bool,
    },
    /// Elaborate a Silicon source file and compare the canonical core IR with `out`: print
    /// `ok`, or the first line that differs. With `--names`, then compare the name map too.
    Validate {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The core IR to compare, such as the output of `elab`.
        out: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
        /// The name map to compare after the design, such as the output of `names`.
        #[arg(long)]
        names: Option<PathBuf>,
    },
    /// Elaborate a Silicon source file and write its core IR, its name map, and its Verilog.
    ///
    /// Write `F.sil`, `F.names`, `F.svnames`, and `F.sv` next to the source, or at `--out`.
    /// `F.svnames` maps each port, register, memory, and instance of `F.sv` to its core name.
    /// For a design with a memory, also write `F.models.sv` with one memory model for each
    /// memory configuration. The Lean `silicon-check` validates the elaboration first. Print
    /// `validated` or `not validated`, or the first error. A design error touches no file. A
    /// later failure removes each artifact at the prefix.
    Build {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        #[command(flatten)]
        validation: Validation,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
        /// The path of each artifact without its extension, for example `out/counter` for
        /// `out/counter.sil` and `out/counter.sv`. The command makes each missing directory of
        /// the path.
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Elaborate a Silicon source file, write and validate `OUT.sil` and `OUT.names`, then run
    /// the checker `silicon-check certify`, which writes the certificate `OUT.cert`.
    /// Print the output of the checker: `ok`, or the first error.
    Certify {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
        /// The path prefix of the artifacts and of the certificate `OUT.cert`. The command makes
        /// each missing directory of the path.
        out: PathBuf,
    },
    /// Print the fuel that the elaboration of a Silicon source file and its lowering use, then
    /// the units of each instantiation, or the first error.
    Cost {
        #[command(flatten)]
        budget: Budgets,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
        /// The top selection: a module name, then literal arguments in parentheses. A module
        /// with no parameters also takes the name alone.
        #[arg(long, allow_hyphen_values = true)]
        top: String,
    },
    /// Print the AST of a Silicon source file, or the first syntax error.
    Parse {
        /// The most depth of brackets, and the most height of an expression or a type.
        #[arg(long, default_value_t = syntax_depth::DEFAULT, value_parser = syntax_depth::parse)]
        syntax_depth: usize,
        #[command(flatten)]
        deps: Deps,
        file: PathBuf,
    },
    /// Print the Verilog of a checked core IR file through CIRCT (`firtool`).
    Verilog {
        /// Print one memory model for each memory configuration instead.
        #[arg(long)]
        models: bool,
        #[command(flatten)]
        validation: Validation,
        file: PathBuf,
    },
}

/// The dependency map of a source command (front-end spec, sections 8 and 11.6).
#[derive(Args)]
pub struct Deps {
    /// The dependency map. Without it, the map is empty, and the workspace is the file alone.
    #[arg(long)]
    deps: Option<PathBuf>,
}

/// The budgets of an elaboration (front-end spec, section 5.4).
#[derive(Args)]
pub struct Budgets {
    /// The most depth of brackets, and the most height of an expression or a type.
    #[arg(long, default_value_t = syntax_depth::DEFAULT, value_parser = syntax_depth::parse)]
    syntax_depth: usize,
    /// The cost units that the elaboration can use.
    #[arg(long, default_value_t = elab::Budget::default().fuel, value_parser = natural)]
    fuel: u64,
    /// The most active calls, constants in progress, and instantiations in progress.
    #[arg(long, default_value_t = elab::Budget::default().depth, value_parser = natural)]
    depth: u64,
}

impl Budgets {
    /// The flags that give these budgets to `silicon-check`.
    fn flags(&self) -> [String; 6] {
        [
            "--syntax-depth".to_owned(),
            self.syntax_depth.to_string(),
            "--fuel".to_owned(),
            self.fuel.to_string(),
            "--depth".to_owned(),
            self.depth.to_string(),
        ]
    }

    fn elab(&self) -> elab::Budget {
        elab::Budget {
            fuel: self.fuel,
            depth: self.depth,
        }
    }
}

/// A natural number as `silicon-check` reads it: decimal digits, with one `_` between two
/// digits. A number above `u64::MAX` is `u64::MAX`, which no elaboration can use up.
fn natural(text: &str) -> Result<u64, String> {
    let groups: Vec<&str> = text.split('_').collect();
    if groups
        .iter()
        .any(|g| g.is_empty() || !g.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(format!("`{text}` is not a natural number"));
    }
    let digits: String = groups.concat();
    Ok(digits.parse::<u64>().unwrap_or(u64::MAX))
}

/// The value of `--syntax-depth`.
mod syntax_depth {
    pub const DEFAULT: usize = parse::DEFAULT_SYNTAX_DEPTH;

    /// A number from 1 to the cap of the library.
    pub fn parse(text: &str) -> Result<usize, String> {
        match text.parse::<usize>() {
            Ok(depth) if (1..=parse::MAX_SYNTAX_DEPTH).contains(&depth) => Ok(depth),
            Ok(_) => Err(format!(
                "the syntax depth must be from 1 to {}",
                parse::MAX_SYNTAX_DEPTH
            )),
            Err(e) => Err(e.to_string()),
        }
    }
}

/// The exit code of a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Success,
    DesignError,
    UsageError,
    /// A core error other than a cycle in the lowered design: a defect of the elaborator.
    Defect,
}

impl From<Exit> for ExitCode {
    fn from(exit: Exit) -> ExitCode {
        match exit {
            Exit::Success => ExitCode::SUCCESS,
            Exit::DesignError => ExitCode::from(1),
            Exit::UsageError => ExitCode::from(2),
            Exit::Defect => ExitCode::from(3),
        }
    }
}

/// The output text of a command and its exit code.
type Output = (String, Exit);

/// A usage error, an input error, or an output error, with its message.
struct Usage(String);

impl From<io::Error> for Usage {
    fn from(e: io::Error) -> Usage {
        Usage(e.to_string())
    }
}

impl From<ToolError> for Usage {
    fn from(e: ToolError) -> Usage {
        Usage(e.to_string())
    }
}

/// Runs `command`. Design errors and results go to `out`; a usage error goes
/// to stderr.
pub fn execute(command: &Command, input: impl BufRead, mut out: impl Write) -> Exit {
    match dispatch(command, input, &mut out) {
        Ok(exit) => exit,
        Err(Usage(message)) => {
            // A failed write to stderr has no better channel to report to.
            let _ = writeln!(io::stderr(), "silicon: {message}");
            Exit::UsageError
        }
    }
}

// One arm for each command, so the match grows with the commands.
#[allow(clippy::too_many_lines)]
fn dispatch(command: &Command, input: impl BufRead, out: &mut impl Write) -> Result<Exit, Usage> {
    match command {
        Command::Check { file } => with_design(file, out, |_, _, out| {
            writeln!(out, "ok")?;
            Ok(Exit::Success)
        }),
        // The formatter prints the canonical form of the parsed design once
        // the checker accepts it.
        Command::Fmt { file } => with_design(file, out, |ast, _, out| {
            out.write_all(print(&canonicalize(&ast)).as_bytes())?;
            Ok(Exit::Success)
        }),
        // Without `--top`, the file is core IR, which has no dependency map. Lean also gives a
        // usage error here.
        Command::Run {
            deps: Deps { deps: Some(_) },
            top: None,
            ..
        } => Err(Usage(
            "the flag `--deps` needs `--top`: `run` without `--top` reads a core IR file"
                .to_owned(),
        )),
        Command::Run {
            file, top: None, ..
        } => with_design(file, out, |_, design, out| simulate(&design, input, out)),
        Command::Run {
            budget,
            deps,
            file,
            top: Some(top),
        } => match read_files(file, deps)? {
            Ok(sources) => run_source(&sources.files, top, budget, input, out),
            Err(line) => write_output(line, out),
        },
        Command::Elab {
            budget,
            deps,
            file,
            top,
        } => with_files(file, deps, out, |files| elab_source(files, top, budget)),
        Command::Observe {
            budget,
            deps,
            file,
            top,
        } => with_files(file, deps, out, |files| observe_source(files, top, budget)),
        Command::Names {
            budget,
            deps,
            file,
            top,
        } => with_files(file, deps, out, |files| names_source(files, top, budget)),
        Command::Contract {
            budget,
            deps,
            file,
            top,
        } => with_files(file, deps, out, |files| contract_source(files, top, budget)),
        Command::Schema {
            budget,
            deps,
            file,
            top,
            lean,
        } => with_files(file, deps, out, |files| {
            schema_source(files, top, *lean, budget)
        }),
        // Lean reads the core IR after the source files, so pass 0 comes first. The name map
        // comes after the core IR.
        Command::Validate {
            budget,
            deps,
            file,
            out: sil,
            top,
            names,
        } => with_files(file, deps, out, |files| {
            let sil = read_source(sil)?;
            let names = names.as_deref().map(read_source).transpose()?;
            validate_source(files, top, &sil, names.as_deref(), budget)
        }),
        Command::Lower { validation, file } => {
            with_validated_design(file, validation, out, |raw, design, out| {
                out.write_all(lower(&optimized(&raw, &design)?).as_bytes())?;
                Ok(Exit::Success)
            })
        }
        Command::Build {
            budget,
            deps,
            validation,
            file,
            top,
            out: prefix,
        } => with_sources(file, deps, out, |sources| {
            let prefix = prefix.clone().unwrap_or_else(|| default_prefix(file));
            named(&prefix)?;
            build_source(sources, deps, top, budget, validation, &prefix)
        }),
        Command::Certify {
            budget,
            deps,
            file,
            top,
            out: prefix,
        } => {
            named(prefix)?;
            // Rust and Lean must act on the same paths, so a path that is not UTF-8 stops here.
            for path in [file, prefix] {
                if path.to_str().is_none() {
                    return Err(Usage(format!("{}: the path is not UTF-8", path.display())));
                }
            }
            // The refusal comes before the first write and the first delete, so it touches no
            // file. It also comes before the checker runs, which has the same rule.
            refuse_certify_inputs(prefix, &named_inputs(file, deps))?;
            // A failed run leaves no earlier certificate, also a source or usage error (contracts
            // spec, section 9). The command removes only a certificate, and the checker has
            // the same rule for both files.
            let cert = artifact(prefix, "cert");
            refuse_foreign(&cert, false)?;
            refuse_foreign(&temp(&cert), true)?;
            // The checker clears `OUT.lean`, and only a directory of an earlier run. The same
            // rule here stops the command before it writes `OUT.sil` and `OUT.names`.
            refuse_foreign_folder(&artifact(prefix, "lean"))?;
            remove_stale(&cert)?;
            with_sources(file, deps, out, |sources| {
                certify_source(file, sources, deps, top, budget, prefix)
            })
        }
        Command::Eval {
            budget,
            deps,
            file,
            expr,
        } => with_files(file, deps, out, |files| eval_source(files, expr, budget)),
        Command::Cost {
            budget,
            deps,
            file,
            top,
        } => with_files(file, deps, out, |files| cost_source(files, top, budget)),
        Command::Parse {
            syntax_depth,
            deps,
            file,
        } => with_files(file, deps, out, |files| parse_source(files, *syntax_depth)),
        Command::Verilog {
            models,
            validation,
            file,
        } => with_validated_design(file, validation, out, |raw, design, out| {
            let design = optimized(&raw, &design)?;
            let text = if *models {
                models_verilog(&memory_configs(&design))?
            } else {
                design_verilog(&design)?
            };
            out.write_all(text.as_bytes())?;
            Ok(Exit::Success)
        }),
    }
}

/// The text of a one-file root, or `None` for a root directory (F83). Each member of a
/// directory has a name, and a one-file root has one file with none.
fn root_file(files: &Files) -> Option<&str> {
    match files.root.as_slice() {
        [m] if m.name.is_none() => Some(&m.file),
        _ => None,
    }
}

/// The path of the root of `sources` when it is a root directory (F83).
fn root_directory(sources: &Sources) -> Option<&Path> {
    match root_file(&sources.files) {
        Some(_) => None,
        None => sources.paths.first().map(PathBuf::as_path),
    }
}

/// The bytes that `silicon-check` reads from its pipe: the text of a one-file root. A root
/// directory gives its path instead (`root_directory`), so its members need no bytes here.
fn root_text(files: &Files) -> &[u8] {
    root_file(files).map_or(&[], str::as_bytes)
}

/// The prefix of the artifacts of `build` without `--out` (section 8.1): the root file without
/// its extension, or a root directory without its last `/` (F83). Thus `lib/rocket/` gives
/// `lib/rocket.sil`, next to the directory and outside it.
fn default_prefix(file: &Path) -> PathBuf {
    if file.is_dir() {
        file.components().collect()
    } else {
        file.with_extension("")
    }
}

/// The source files of a command: the root alone, or the workspace of a dependency map.
type Files = package::Workspace<String>;

/// Writes the output of a command and gives its exit code.
fn write_output((text, exit): Output, out: &mut impl Write) -> Result<Exit, Usage> {
    out.write_all(text.as_bytes())?;
    Ok(exit)
}

/// The source files of a command, with the path of each file that the command read: the root
/// file, the map, and each source file and Lean file of the map. A command that writes files
/// must write none of them.
struct Sources {
    files: Files,
    paths: Vec<PathBuf>,
}

/// Reads the source files of the root file `file` and runs `then` on them, then writes its
/// output. A design error of pass 0 is the output instead.
fn with_files<W: Write>(
    file: &Path,
    deps: &Deps,
    out: &mut W,
    then: impl FnOnce(&Files) -> Result<Output, Usage>,
) -> Result<Exit, Usage> {
    with_sources(file, deps, out, |sources| then(&sources.files))
}

/// `with_files` for a command that writes files: `then` also gets the paths of the files.
fn with_sources<W: Write>(
    file: &Path,
    deps: &Deps,
    out: &mut W,
    then: impl FnOnce(&Sources) -> Result<Output, Usage>,
) -> Result<Exit, Usage> {
    let output = match read_files(file, deps)? {
        Ok(sources) => then(&sources)?,
        Err(line) => line,
    };
    write_output(output, out)
}

/// A directory of a command (section 11.6, F83), as Lean `Cli.readDirectory`: the listing to
/// hash, and its members in member order, each with its name and its text.
fn read_directory(dir: &Path) -> Result<(Vec<u8>, Vec<Member<String>>), Usage> {
    let members = discover::members(dir).map_err(Usage)?;
    let names: Vec<(&str, &[u8])> = members
        .iter()
        .map(|m| (m.name.as_str(), m.bytes.as_slice()))
        .collect();
    let listing = package::listing(&names);
    let files = members
        .into_iter()
        .map(|m| Member {
            name: Some(m.name),
            file: m.text,
        })
        .collect();
    Ok((listing, files))
}

/// The root of a command, as Lean `Cli.readRoot`: a file, or a root directory (section 9.7,
/// F83). The type of the path in the file system decides, and a link to a directory names a
/// directory. The result is the files of the root.
fn read_root(file: &Path) -> Result<Vec<Member<String>>, Usage> {
    if file.is_dir() {
        return Ok(read_directory(file)?.1);
    }
    Ok(vec![Member::file(read_source(file)?)])
}

/// The source files of the root `file`: the root alone, or the workspace of the map of
/// `--deps` after pass 0 (section 6.2), as Lean `Cli.withFiles`. The steps come in order: the
/// map file, the checks of the map, the root, the packages in index order, the Lean files in
/// file order (slice 6a), and the digests. A missing file, a file that is not valid UTF-8, and a
/// broken rule of the discovery are usage errors. An `S023` prints without a file. A path of the
/// map is relative to the directory of the map.
fn read_files(file: &Path, deps: &Deps) -> Result<Result<Sources, Output>, Usage> {
    let Some(map_path) = &deps.deps else {
        return Ok(Ok(Sources {
            files: Files::of_root(read_root(file)?),
            paths: vec![file.to_path_buf()],
        }));
    };
    let map = match package::check(&read_source(map_path)?) {
        Ok(map) => map,
        Err(e) => return Ok(Err(report_line(None, e.code, e.pos, &e.message))),
    };
    let root = read_root(file)?;
    let dir = map_path.parent().unwrap_or(Path::new(""));
    let read = |path: &str| {
        let path = dir.join(path);
        let read = fs::read(&path).map_err(|e| Usage(format!("{}: {e}", path.display())))?;
        let text = std::str::from_utf8(&read)
            .map_err(|_| Usage(format!("{}: not valid UTF-8", path.display())))?
            .to_owned();
        Ok((read, text))
    };
    let mut bytes = Vec::new();
    let mut texts = Vec::new();
    for path in map.paths() {
        let (b, t) = if path.ends_with('/') {
            read_directory(&dir.join(path))?
        } else {
            let (b, t) = read(path)?;
            (b, vec![Member::file(t)])
        };
        bytes.push(b);
        texts.push(t);
    }
    let leans: Vec<_> = map
        .lean_paths()
        .map(|path| read(path).map(|(bytes, _)| bytes))
        .collect::<Result<_, Usage>>()?;
    if let Err(e) = map.check_digests(&bytes, &leans) {
        return Ok(Err(report_line(None, e.code, e.pos, &e.message)));
    }
    let paths = map_inputs(file, map_path, map.paths().chain(map.lean_paths()));
    let files = map.workspace(root, texts);
    Ok(Ok(Sources { files, paths }))
}

/// The input files that the arguments of a command name, before pass 0 runs: the root file,
/// the map, and each file that the map lists. The list comes from the syntax of the map alone
/// (`package::listed`), so a map that fails a later check of pass 0 still protects its files.
/// A map that does not read or does not parse lists no file.
fn named_inputs(file: &Path, deps: &Deps) -> Vec<PathBuf> {
    let Some(map_path) = &deps.deps else {
        return vec![file.to_path_buf()];
    };
    let listed = read_source(map_path).map_or_else(|_| Vec::new(), |text| package::listed(&text));
    map_inputs(file, map_path, listed.iter().map(String::as_str))
}

/// The path of each file that a command with the root file `file` and the map at `map_path`
/// reads: the root file, the map, and each file of `listed`, the paths of the source files and
/// the Lean files in the map.
fn map_inputs<'a>(
    file: &Path,
    map_path: &Path,
    listed: impl Iterator<Item = &'a str>,
) -> Vec<PathBuf> {
    let dir = map_path.parent().unwrap_or(Path::new(""));
    [file.to_path_buf(), map_path.to_path_buf()]
        .into_iter()
        .chain(listed.map(|path| dir.join(path)))
        .collect()
}

/// The parse of each file of `files` with the syntax depth `depth`, in index order. The parser
/// recurses, so it runs on a thread with a stack for the depth. If the machine cannot give the
/// stack, the command fails before it parses.
fn parse_files(files: &Files, depth: usize) -> Result<package::Workspace<parse::Parse>, Usage> {
    files
        .borrowed()
        .try_map(|file, text| parse::parse_file(text, depth, file))
        .map_err(|e| Usage(e.to_string()))
}

/// The output and the exit code of `parse`: pass 1 over each file in index order, then the AST
/// dump of the root, or the first syntax error as a line, as Lean `parseOutcome`. A root
/// directory with more than one member dumps each member in member order, after a line
/// `(file "<name>")` with the name of the member, the form of the file field of a record
/// (section 8.2, F83).
fn parse_source(files: &Files, depth: usize) -> Result<Output, Usage> {
    let parsed = parse_files(files, depth)?;
    if let Some(e) = parsed.files().find_map(|p| p.errors().first()) {
        return Ok(error_line(files, e.code, e.pos, &e.message));
    }
    let several = parsed.root.len() > 1;
    let mut dump = String::new();
    for m in &parsed.root {
        if several {
            dump.push_str("(file ");
            parse::quote(m.name.as_deref().unwrap_or_default(), &mut dump);
            dump.push_str(")\n");
        }
        let text = m.file.dump().map_err(|e| Usage(e.to_string()))?;
        dump.push_str(&text.unwrap_or_default());
    }
    Ok((dump, Exit::Success))
}

/// The files of `files` after the passes before elaboration, or the line of the first
/// error. Each of the passes 1 to 4 runs over all files in index order before the next pass
/// (section 6.2). Each pass runs on the front-end thread. If the machine cannot give a stack,
/// the command fails.
fn load(files: &Files, depth: usize) -> Result<Result<resolve::Resolved, Output>, Usage> {
    let parsed = parse_files(files, depth)?;
    let resolved = match resolve::resolve_files(parsed) {
        Ok(resolved) => resolved,
        Err(resolve::Failed::Parse(parsed)) => {
            return Ok(Err(match parsed.errors().first() {
                Some(e) => error_line(files, e.code, e.pos, &e.message),
                None => (String::new(), Exit::DesignError),
            }));
        }
        Err(resolve::Failed::Names(e)) => {
            return Ok(Err(first_line(files, &e, |e| (e.code, e.pos, &e.message))));
        }
        Err(resolve::Failed::Stack(e)) => return Err(stack(e)),
    };
    match typeck::check(resolved) {
        Ok(checked) => Ok(Ok(checked)),
        Err(typeck::Failed::Errors(e)) => {
            Ok(Err(first_line(files, &e, |e| (e.code, e.pos, &e.message))))
        }
        Err(typeck::Failed::Stack(e)) => Err(stack(e)),
    }
}

fn stack(e: parse::StackError) -> Usage {
    Usage(e.to_string())
}

/// The output of an evaluation or an elaboration that did not end: a usage error, or a defect.
fn abort(files: &Files, a: elab::Abort) -> Result<Output, Usage> {
    match a {
        elab::Abort::Usage(message) => Err(Usage(message)),
        elab::Abort::Stack(e) => Err(stack(e)),
        elab::Abort::Defect(message) => Ok(defect(&files.expand(usize::MAX, &message))),
    }
}

/// The output and the exit code of `eval`: the serialization of the value of `expr` in the
/// file scope of the root of `files`, or the first error of the files, then of the expression.
fn eval_source(files: &Files, expr: &str, budget: &Budgets) -> Result<Output, Usage> {
    let depth = budget.syntax_depth;
    let file = match load(files, depth)? {
        Ok(file) => file,
        Err(line) => return Ok(line),
    };
    let command = file.command_file();
    let expr = match parse::parse_expr(expr, depth, command).map_err(|e| Usage(e.to_string()))? {
        Ok(expr) => expr,
        Err(e) => return Ok(first_line(files, &e, |e| (e.code, e.pos, &e.message))),
    };
    let expr = match resolve::resolve_expr(&file, expr).map_err(stack)? {
        Ok(expr) => expr,
        Err(e) => return Ok(first_line(files, &e, |e| (e.code, e.pos, &e.message))),
    };
    let expr = match typeck::check_expr(&file, expr) {
        Ok(expr) => expr,
        Err(typeck::Failed::Errors(e)) => {
            return Ok(first_line(files, &e, |e| (e.code, e.pos, &e.message)));
        }
        Err(typeck::Failed::Stack(e)) => return Err(stack(e)),
    };
    let (mut value, used) = match elab::eval(&file, &expr, budget.elab()) {
        Ok(Ok(done)) => done,
        Ok(Err(e)) => return Ok(error_line(files, e.code, e.pos, &e.message)),
        Err(a) => return abort(files, a),
    };
    // The result pays its length in bytes from the fuel that remains, before the text exists
    // (design section 8).
    let len = value.serialized_len();
    let left = budget.fuel.saturating_sub(used);
    if left < len {
        let need = used.saturating_add(len);
        let message = format!(
            "the fuel cannot pay {len} unit(s) of the result; {left} remain; \
             raise --fuel to at least {need}"
        );
        return Ok(error_line(
            files,
            elab::Code::S015,
            Pos {
                file: command,
                line: 1,
                col: 1,
            },
            &message,
        ));
    }
    Ok((value.serialize() + "\n", Exit::Success))
}

/// The records of an elaboration with its outcome, in the order of the stages: an error keeps
/// the records before it.
type Observed<T> = (Vec<String>, Result<T, Output>);

/// The elaboration of the top selection `top` of `source` and its lowering, with the records
/// of the elaboration, or the output and the exit code of the first failure. A top selection
/// that is not a module name with literal arguments is a usage error.
fn observed_lowered(
    files: &Files,
    top: &str,
    budget: &Budgets,
) -> Result<Observed<(elab::Design, elab::Lowered)>, Usage> {
    let file = match load(files, budget.syntax_depth)? {
        Ok(file) => file,
        Err(line) => return Ok((Vec::new(), Err(line))),
    };
    let observed = match elab::observe(&file, top, budget.syntax_depth, budget.elab()) {
        Ok(observed) => observed,
        Err(a) => return Ok((Vec::new(), Err(abort(files, a)?))),
    };
    let records = observed.records;
    let design = match observed.outcome {
        Ok(design) => design,
        Err(e) => return Ok((records, Err(error_line(files, e.code, e.pos, &e.message)))),
    };
    Ok(match design.lower().map_err(stack)? {
        Ok(lowered) => (records, Ok((design, lowered))),
        Err(f) => (records, Err(failure(files, f))),
    })
}

/// `observed_lowered` without the records.
fn lowered(
    files: &Files,
    top: &str,
    budget: &Budgets,
) -> Result<Result<(elab::Design, elab::Lowered), Output>, Usage> {
    Ok(observed_lowered(files, top, budget)?.1)
}

/// A lowered design that passed the core check of pass 6.
struct Checked {
    design: elab::Design,
    lowered: elab::Lowered,
    typed: typed::Design,
}

/// `observed_lowered`, then the core check of pass 6.
fn observed_checked(
    files: &Files,
    top: &str,
    budget: &Budgets,
) -> Result<Observed<Checked>, Usage> {
    let (records, outcome) = observed_lowered(files, top, budget)?;
    let outcome = match outcome {
        Ok((design, lowered)) => match elab::check(&lowered.design) {
            Ok(typed) => Ok(Checked {
                design,
                lowered,
                typed,
            }),
            Err(f) => Err(failure(files, f)),
        },
        Err(line) => Err(line),
    };
    Ok((records, outcome))
}

/// `observed_checked` without the records.
fn checked(files: &Files, top: &str, budget: &Budgets) -> Result<Result<Checked, Output>, Usage> {
    Ok(observed_checked(files, top, budget)?.1)
}

/// The output of a failure of the lowering or of its check. A defect prints on stderr.
fn failure(files: &Files, f: elab::Failure) -> Output {
    match f {
        elab::Failure::Source(e) => error_line(files, e.code, e.pos, &e.message),
        elab::Failure::Defect(message) => defect(&files.expand(usize::MAX, &message)),
    }
}

fn defect(message: &str) -> Output {
    // A failed write to stderr has no better channel to report to.
    let _ = writeln!(io::stderr(), "silicon: defect of the elaborator: {message}");
    (String::new(), Exit::Defect)
}

/// The output and the exit code of `cost`: the fuel that the elaboration of the top
/// selection `top` and its lowering use, then the units of each instantiation by emitted
/// name, or the first error. It does not run the core check, so a design with a cycle has a
/// cost.
fn cost_source(files: &Files, top: &str, budget: &Budgets) -> Result<Output, Usage> {
    Ok(match lowered(files, top, budget)? {
        Ok((_, lowered)) => (lowered.cost(), Exit::Success),
        Err(line) => line,
    })
}

/// The output and the exit code of `observe` (section 8): the record lines, then the first
/// error of any stage of `elab` after them. A success prints the records only.
fn observe_source(files: &Files, top: &str, budget: &Budgets) -> Result<Output, Usage> {
    let (records, outcome) = observed_checked(files, top, budget)?;
    // A record holds serializations (section 8.2), so it has no mark to expand.
    let mut text = String::new();
    for r in &records {
        text.push_str(r);
        text.push('\n');
    }
    let exit = match outcome {
        Ok(_) => Exit::Success,
        Err((line, exit)) => {
            text.push_str(&line);
            exit
        }
    };
    Ok((text, exit))
}

/// The output and the exit code of `elab`: the canonical text of the lowered design.
fn elab_source(files: &Files, top: &str, budget: &Budgets) -> Result<Output, Usage> {
    Ok(match checked(files, top, budget)? {
        Ok(c) => (canonical(&c.lowered.design), Exit::Success),
        Err(line) => line,
    })
}

fn canonical(design: &ast::Design) -> String {
    print(&canonicalize(design))
}

/// The name map of the checked design `c` of `files` (section 7.1). A position in a dependency
/// or a member names the path of its error line (`Workspace::table`).
fn name_map(files: &Files, c: &Checked) -> String {
    c.design.name_map(&files.table())
}

/// The output and the exit code of `names` (section 8): the name map of the top selection
/// `top`. It runs the stages of `elab`, so it accepts a design when `elab` accepts it.
fn names_source(files: &Files, top: &str, budget: &Budgets) -> Result<Output, Usage> {
    Ok(match checked(files, top, budget)? {
        Ok(c) => (name_map(files, &c), Exit::Success),
        Err(line) => line,
    })
}

/// The output and the exit code of `contract` (section 8, slice 6a), as Lean `Cli.contractText`:
/// the line of the attachment of the top, or no output for a top without an attachment. It runs
/// the stages of `elab`, so it accepts a design when `elab` accepts it.
fn contract_source(files: &Files, top: &str, budget: &Budgets) -> Result<Output, Usage> {
    Ok(match checked(files, top, budget)? {
        Ok(c) => (
            c.design
                .contract()
                .map(|line| format!("{line}\n"))
                .unwrap_or_default(),
            Exit::Success,
        ),
        Err(line) => line,
    })
}

/// The output and the exit code of `schema` (section 8, slice 6a), as Lean `Cli.schemaText`: the
/// binding schema of the top, or with `lean` the text of the actual module, or `C002` for a
/// design that reaches an extern. It runs the stages of `elab`.
fn schema_source(files: &Files, top: &str, lean: bool, budget: &Budgets) -> Result<Output, Usage> {
    let c = match checked(files, top, budget)? {
        Ok(c) => c,
        Err(line) => return Ok(line),
    };
    let text = if lean {
        c.design
            .actual(&canonicalize(&c.lowered.design))
            .map(|r| r.map_err(|e| error_line(files, e.code, e.pos, &e.message)))
    } else {
        c.design.binding_schema().map(Ok)
    };
    Ok(match text {
        Some(Ok(text)) => (text, Exit::Success),
        Some(Err(line)) => line,
        None => defect("the top is not a done instantiation"),
    })
}

/// The output and the exit code of `validate` (section 8): elaborate the source, parse and
/// check `sil` with the core checker, then compare the canonical texts. With the name map
/// `names` of the compiler, then compare the name maps byte for byte.
fn validate_source(
    files: &Files,
    top: &str,
    sil: &str,
    names: Option<&str>,
    budget: &Budgets,
) -> Result<Output, Usage> {
    let c = match checked(files, top, budget)? {
        Ok(c) => c,
        Err(line) => return Ok(line),
    };
    let raw = match parse(sil).and_then(|raw| check(&raw).map(|_| raw)) {
        Ok(raw) => raw,
        Err(diagnostic) => return Ok((format!("{diagnostic}\n"), Exit::DesignError)),
    };
    let reference = canonical(&c.lowered.design);
    let got = canonical(&raw);
    if reference != got {
        return Ok((mismatch(&reference, &got, "") + "\n", Exit::DesignError));
    }
    let map = names.map(|names| (name_map(files, &c), names));
    Ok(match map {
        Some((reference, got)) if reference != got => (
            mismatch(&reference, got, " of the name map") + "\n",
            Exit::DesignError,
        ),
        _ => ("ok\n".to_owned(), Exit::Success),
    })
}

/// The output and the exit code of `build`: the core IR in `PREFIX.sil`, the Verilog of the
/// design in `PREFIX.sv` with its name map `PREFIX.svnames`, and the Verilog of the memory
/// models in `PREFIX.models.sv`, in the
/// order of spec section 8.1. A design without a memory gets no models file. Rust elaborates, the command writes
/// `PREFIX.sil`, Lean validates, and then the backend runs on the text that Lean checks. So a
/// failure of the backend cannot hide a disagreement of Lean. A Lean rejection of a source
/// that Rust accepted is a defect of the Rust front end, and it leaves no artifact. A write
/// goes to a `.tmp` file and then renames, so no artifact is partial. Each exit leaves at most
/// the artifacts of one build: the write of `PREFIX.sil` removes an old `PREFIX.sv`, an old
/// `PREFIX.svnames`, and an old `PREFIX.models.sv` first, and a later failure, also of the backend, removes each artifact
/// and the temp files. No file is
/// touched if an artifact path or its temp file is a file that the command read. The command makes each
/// missing directory of the prefix after the elaboration, and a failure removes the directories
/// that it made and that hold no file. The command takes no lock,
/// as a compiler output does not: two builds at the same time into one prefix can mix their
/// files.
fn build_source(
    sources: &Sources,
    deps: &Deps,
    top: &str,
    budget: &Budgets,
    validation: &Validation,
    prefix: &Path,
) -> Result<Output, Usage> {
    let files = &sources.files;
    let c = match checked(files, top, budget)? {
        Ok(c) => c,
        Err(line) => return Ok(line),
    };
    let mut artifacts = Artifacts::of(prefix)?;
    artifacts.prepare(|a| a.paths().to_vec(), &sources.paths)?;
    let sil = canonical(&c.lowered.design);
    let _ = fs::remove_file(&artifacts.sv);
    let _ = fs::remove_file(&artifacts.models);
    let _ = fs::remove_file(&artifacts.svnames);
    write_artifact(&artifacts.sil, &sil).inspect_err(|_| artifacts.remove())?;
    write_artifact(&artifacts.names, &name_map(files, &c)).inspect_err(|_| artifacts.remove())?;
    let backend = || backend(&sil);
    if validation.no_validate {
        return emit(backend, &artifacts, "not validated\n");
    }
    let mut flags = budget.flags().to_vec();
    if let Some(map) = &deps.deps {
        flags.extend(["--deps".to_owned(), map.to_string_lossy().into_owned()]);
    }
    let verdict = validate_elaboration(
        root_text(files),
        root_directory(sources),
        top,
        &artifacts.sil,
        &artifacts.names,
        &flags,
    );
    finish(verdict, &artifacts, backend, &mut io::stderr())
}

/// Removes the file `path` if it exists. Another failure is a usage error.
fn remove_stale(path: &Path) -> Result<(), Usage> {
    match fs::remove_file(path) {
        Err(e) if e.kind() != io::ErrorKind::NotFound => {
            Err(Usage(format!("{}: {e}", path.display())))
        }
        _ => Ok(()),
    }
}

/// `certify` (contracts spec, section 3): the stages of `elab`, then the artifacts `OUT.sil` and
/// `OUT.names` and their validation, as `build` does, with each missing directory of `OUT`. A
/// failure keeps the artifacts that it wrote, and it removes each directory that the command
/// made and that holds no file. Then `silicon-check certify` builds the Lean
/// modules, checks the proof, and writes `OUT.cert`. This command builds nothing, and its output
/// is the output of the checker, which the certificate trusts. A Lean rejection of the
/// elaboration is a defect of the Rust front end.
fn certify_source(
    file: &Path,
    sources: &Sources,
    deps: &Deps,
    top: &str,
    budget: &Budgets,
    prefix: &Path,
) -> Result<Output, Usage> {
    let files = &sources.files;
    let c = match checked(files, top, budget)? {
        Ok(c) => c,
        Err(line) => return Ok(line),
    };
    let mut artifacts = Artifacts::of(prefix)?;
    artifacts.prepare(|a| vec![&a.sil, &a.names], &sources.paths)?;
    let run = || -> Result<Output, Usage> {
        write_artifact(&artifacts.sil, &canonical(&c.lowered.design))?;
        write_artifact(&artifacts.names, &name_map(files, &c))?;
        let mut flags = budget.flags().to_vec();
        if let Some(map) = &deps.deps {
            let Some(map) = map.to_str() else {
                return Err(Usage(format!(
                    "{}: the map path is not UTF-8",
                    map.display()
                )));
            };
            flags.extend(["--deps".to_owned(), map.to_owned()]);
        }
        let verdict = validate_elaboration(
            root_text(files),
            root_directory(sources),
            top,
            &artifacts.sil,
            &artifacts.names,
            &flags,
        );
        match verdict {
            Ok(Elaborated::Accepted) => {}
            Ok(Elaborated::Defect(report)) => {
                // A failed write to stderr has no better channel to report to.
                let mut err = io::stderr();
                let _ = write!(err, "silicon: defect of the front end: Lean disagrees: ");
                let _ = err.write_all(&report);
                return Ok((String::new(), Exit::Defect));
            }
            Err(message) => return Err(Usage(message)),
        }
        let certified = certify(file, top, prefix, &flags).map_err(Usage)?;
        let exit = match certified.code {
            Some(0) => Exit::Success,
            Some(1) => Exit::DesignError,
            Some(3) => Exit::Defect,
            _ => Exit::UsageError,
        };
        Ok((
            String::from_utf8_lossy(&certified.stdout).into_owned(),
            exit,
        ))
    };
    let output = run();
    // A failure keeps the artifacts that it wrote (front-end spec, section 8.1), so only a
    // directory that holds no file goes.
    if !matches!(output, Ok((_, Exit::Success))) {
        artifacts.remove_folders();
    }
    output
}

/// The design `design`, whose text is `raw`, after the core-to-core passes: the form that the
/// backend lowers (ADR 0011). The result of a pass that the checker rejects is a defect.
fn optimized(raw: &ast::Design, design: &typed::Design) -> Result<typed::Design, Usage> {
    check(&prune(raw, design)).map_err(|d| Usage(format!("defect of the pass `prune`: {d}")))
}

/// The Verilog of the core IR text `sil`: the design, and one memory model for each memory
/// configuration. The two texts are those of `verilog` and of `verilog --models`, which LEC
/// reads (core IR spec, section 8.1). Together they define each memory module that the design
/// instantiates. The backend gets the text that Lean checks, as `lower` and `verilog` do, so a text
/// that Rust cannot parse or check is a defect.
fn backend(sil: &str) -> Result<Result<Verilog, Output>, Usage> {
    let (raw, typed) = match parse(sil).and_then(|raw| check(&raw).map(|typed| (raw, typed))) {
        Ok(checked) => checked,
        Err(diagnostic) => return Ok(Err(defect(&diagnostic.to_string()))),
    };
    let optimized = optimized(&raw, &typed)?;
    let design = design_verilog(&optimized)?;
    // The map names each register of the core text, and a register that the pass drops has no
    // Verilog name.
    let names = verilog_names(&typed, &design);
    let configs = memory_configs(&optimized);
    let models = if configs.is_empty() {
        None
    } else {
        Some(models_verilog(&configs)?)
    };
    Ok(Ok(Verilog {
        design,
        names,
        models,
    }))
}

/// The Verilog of one build.
struct Verilog {
    /// The text of the design, as `verilog` prints it.
    design: String,
    /// The Verilog name map of the design (core IR spec, section 7.3).
    names: String,
    /// The text of the memory models, as `verilog --models` prints it. A design without a
    /// memory has none.
    models: Option<String>,
}

/// The step after the verdict of Lean: run `backend` and write the Verilog if Lean accepted.
/// Otherwise remove the artifacts, and a rejection is a defect of the Rust front end with the
/// Lean text on `err`. The backend runs only after the verdict.
fn finish(
    verdict: Result<Elaborated, String>,
    artifacts: &Artifacts,
    backend: impl FnOnce() -> Result<Result<Verilog, Output>, Usage>,
    err: &mut impl Write,
) -> Result<Output, Usage> {
    match verdict {
        Ok(Elaborated::Accepted) => emit(backend, artifacts, "validated\n"),
        Ok(Elaborated::Defect(report)) => {
            artifacts.remove();
            // A failed write to stderr has no better channel to report to.
            let _ = write!(err, "silicon: defect of the front end: Lean disagrees: ");
            let _ = err.write_all(&report);
            Ok((String::new(), Exit::Defect))
        }
        Err(message) => {
            artifacts.remove();
            Err(Usage(message))
        }
    }
}

/// Runs `backend`, writes its Verilog, and prints `status`. The models file and the name map
/// come first, so a design file never waits for them. A failure removes the artifacts.
fn emit(
    backend: impl FnOnce() -> Result<Result<Verilog, Output>, Usage>,
    artifacts: &Artifacts,
    status: &str,
) -> Result<Output, Usage> {
    let output = backend().and_then(|verilog| match verilog {
        Ok(verilog) => verilog
            .models
            .as_deref()
            .map_or(Ok(()), |models| write_artifact(&artifacts.models, models))
            .and_then(|()| write_artifact(&artifacts.svnames, &verilog.names))
            .and_then(|()| write_artifact(&artifacts.sv, &verilog.design))
            .map(|()| (status.to_owned(), Exit::Success)),
        Err(output) => Ok(output),
    });
    if !matches!(output, Ok((_, Exit::Success))) {
        artifacts.remove();
    }
    output
}

/// The artifact paths of one build: `PREFIX.sil`, the name map `PREFIX.names`, the memory
/// models `PREFIX.models.sv`, the Verilog name map `PREFIX.svnames`, and the design `PREFIX.sv`.
struct Artifacts {
    sil: PathBuf,
    names: PathBuf,
    models: PathBuf,
    svnames: PathBuf,
    sv: PathBuf,
    /// The directories that this command made for the artifacts, the innermost first.
    made: Vec<PathBuf>,
}

impl Artifacts {
    /// The artifacts with the path prefix `prefix`. The directory of the prefix gets its one
    /// spelling (`resolved`), so each check, each new directory, and each write names the same
    /// file, also for a prefix with `..` after a directory that does not exist yet.
    fn of(prefix: &Path) -> Result<Artifacts, Usage> {
        let prefix = &spelled(prefix)?;
        Ok(Artifacts {
            sil: artifact(prefix, "sil"),
            names: artifact(prefix, "names"),
            models: artifact(prefix, "models.sv"),
            svnames: artifact(prefix, "svnames"),
            sv: artifact(prefix, "sv"),
            made: Vec::new(),
        })
    }

    /// Makes the directories of the artifacts, if no path of `written` or its temp file is a
    /// file of `inputs`. The check comes first, so a refusal touches no file and makes no
    /// directory. It comes again after the directories exist, because a link that another
    /// program makes there can change which file a path names. That refusal removes the new
    /// directories.
    fn prepare(
        &mut self,
        written: fn(&Artifacts) -> Vec<&PathBuf>,
        inputs: &[PathBuf],
    ) -> Result<(), Usage> {
        refuse_inputs(&written(self), inputs)?;
        self.make_folders()?;
        refuse_inputs(&written(self), inputs).inspect_err(|_| self.remove_folders())
    }

    /// Makes each missing directory of the path of the artifacts, as a compiler does for its
    /// output path (front-end spec, section 8.1). A failure removes the directories that it made.
    fn make_folders(&mut self) -> Result<(), Usage> {
        let Some(folder) = self.sil.parent() else {
            return Ok(());
        };
        self.made = folder
            .ancestors()
            .take_while(|a| !a.as_os_str().is_empty() && !a.exists())
            .map(Path::to_path_buf)
            .collect();
        fs::create_dir_all(folder).map_err(|e| {
            self.remove_folders();
            Usage(format!("{}: {e}", folder.display()))
        })
    }

    /// Each artifact path, in the order of the writes.
    fn paths(&self) -> [&PathBuf; 5] {
        [
            &self.sil,
            &self.names,
            &self.models,
            &self.svnames,
            &self.sv,
        ]
    }

    /// Removes each artifact, then the directories of `remove_folders`. A missing file is no
    /// error.
    fn remove(&self) {
        for path in self.paths() {
            let _ = fs::remove_file(path);
        }
        self.remove_folders();
    }

    /// Removes each directory that this command made and that holds no file. `remove_dir` fails
    /// for a directory with an entry, so a file of another program stays with its directory.
    fn remove_folders(&self) {
        for folder in &self.made {
            let _ = fs::remove_dir(folder);
        }
    }
}

/// The prefix `prefix` with the one spelling of its directory (`resolved`). The file name stays.
fn spelled(prefix: &Path) -> Result<PathBuf, Usage> {
    Ok(match (prefix.parent(), prefix.file_name()) {
        (Some(folder), Some(name)) if !folder.as_os_str().is_empty() => {
            resolved(folder)?.join(name)
        }
        _ => prefix.to_path_buf(),
    })
}

/// A usage error for a prefix without a file name, such as `out/` or `out/..`. Its artifacts
/// would be hidden files such as `out/.sil` (front-end spec, section 8.1).
fn named(prefix: &Path) -> Result<(), Usage> {
    let text = prefix.as_os_str().as_encoded_bytes();
    let name = text.rsplit(|b| *b == b'/').next().unwrap_or_default();
    if matches!(name, b"" | b"." | b"..") {
        return Err(Usage(format!(
            "{}: the prefix of the artifacts has no file name; give a name after the \
             directory, for example `out/counter`",
            prefix.display()
        )));
    }
    Ok(())
}

/// The path of an artifact: the prefix, then `.` and the extension.
fn artifact(prefix: &Path, extension: &str) -> PathBuf {
    let mut path = prefix.as_os_str().to_owned();
    path.push(".");
    path.push(extension);
    PathBuf::from(path)
}

/// A usage error if a path of `paths` or its temp file meets a file of `inputs` (`refuse_input`).
fn refuse_inputs(paths: &[&PathBuf], inputs: &[PathBuf]) -> Result<(), Usage> {
    for path in paths {
        refuse_input(path, inputs)?;
        refuse_input(&temp(path), inputs)?;
    }
    Ok(())
}

/// A usage error if `certify` with the prefix `prefix` writes or removes a path that meets a
/// file of `inputs`. The paths are `OUT.sil`, `OUT.names`, and `OUT.cert`, each with its temp
/// file, and the directory `OUT.lean`, whose content the checker removes (contracts spec,
/// sections 8.1 and 9).
fn refuse_certify_inputs(prefix: &Path, inputs: &[PathBuf]) -> Result<(), Usage> {
    let prefix = spelled(prefix)?;
    let files = ["sil", "names", "cert"].map(|extension| artifact(&prefix, extension));
    refuse_inputs(&files.each_ref(), inputs)?;
    refuse_input(&artifact(&prefix, "lean"), inputs)
}

/// A usage error if the path `path`, which the command writes or removes, meets a file of
/// `inputs`: it is the file, it is a directory above the file, or it lies under the file. A
/// write or a delete there would destroy an input.
fn refuse_input(path: &Path, inputs: &[PathBuf]) -> Result<(), Usage> {
    let spelling = resolved(path)?;
    for input in inputs {
        let file = resolved(input)?;
        let meets = if spelling == file || is_hard_link(path, input) {
            "is"
        } else if file.starts_with(&spelling) {
            "holds"
        } else if spelling.starts_with(&file) {
            "lies under"
        } else {
            continue;
        };
        return Err(Usage(format!(
            "{}: the output path {meets} an input file: {}",
            path.display(),
            input.display()
        )));
    }
    Ok(())
}

/// Whether the paths `path` and `input` both exist and name one file by device and inode, which
/// catches a hard link.
fn is_hard_link(path: &Path, input: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    matches!(
        (fs::metadata(path), fs::metadata(input)),
        (Ok(a), Ok(b)) if (a.dev(), a.ino()) == (b.dev(), b.ino())
    )
}

/// The one spelling of `path`: absolute, with each symbolic link of a part that exists
/// resolved, and without `.` and `..`. The parts apply in order. A part that exists resolves
/// before a later `..` applies, so `..` goes up from the target of a link. A part that does not
/// exist yet stays as its text, and `..` after it removes it. A part that exists and does not
/// resolve is a usage error, so no rule passes a path that the command cannot see.
fn resolved(path: &Path) -> Result<PathBuf, Usage> {
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut resolved = PathBuf::new();
    for part in absolute.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            part => {
                resolved.push(part);
                match fs::canonicalize(&resolved) {
                    Ok(real) => resolved = real,
                    Err(_) if is_missing(&resolved) => {}
                    Err(e) => {
                        return Err(Usage(format!(
                            "{}: the command cannot resolve the path: {e}",
                            resolved.display()
                        )));
                    }
                }
            }
        }
    }
    Ok(resolved)
}

/// Whether no file is at `path`: the path or a directory of it does not exist. Another failure
/// of the question, for example a directory without permission, is not this answer.
fn is_missing(path: &Path) -> bool {
    matches!(
        fs::symlink_metadata(path),
        Err(e) if matches!(e.kind(), io::ErrorKind::NotFound | io::ErrorKind::NotADirectory)
    )
}

/// Whether `start`, the first bytes of a file, is the header of a certificate (contracts spec,
/// section 9): the bytes `(certificate `, the digits of a format version, and an LF. Each
/// version counts, so the header also knows a certificate of another format version.
fn is_certificate(start: &[u8]) -> bool {
    start.strip_prefix(b"(certificate ").is_some_and(|rest| {
        let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
        digits > 0 && rest.get(digits) == Some(&b'\n')
    })
}

/// A usage error for a file at `path` that the command did not write. The command removes only
/// a file that it can show to be its own: a file with the header of a certificate. With
/// `stopped`, an empty file is the rest of a stopped write, and it is a file of the command
/// too. No file at `path` is no error.
fn refuse_foreign(path: &Path, stopped: bool) -> Result<(), Usage> {
    let mut start = Vec::new();
    match fs::File::open(path).and_then(|file| file.take(64).read_to_end(&mut start)) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(Usage(format!("{}: {e}", path.display()))),
        Ok(_) => {}
    }
    if is_certificate(&start) || (stopped && start.is_empty()) {
        return Ok(());
    }
    Err(Usage(format!(
        "{}: the file is not a certificate, and the command removes no file that it did not \
         write; remove the file, or give another output prefix",
        path.display()
    )))
}

/// The name of the marker file in the directory `OUT.lean` (contracts spec, section 9). The
/// checker writes the marker.
const MARKER: &str = "silicon-certify.marker";

/// Whether `text`, all bytes of a file, is a marker: the bytes `silicon-certify `, the digits
/// of a format version, and an LF, with no other byte. Each version counts, as for the
/// certificate, so a directory of another checker version stays a directory of the checker.
fn is_marker(text: &[u8]) -> bool {
    text.strip_prefix(b"silicon-certify ").is_some_and(|rest| {
        let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
        digits > 0 && rest[digits..] == *b"\n"
    })
}

/// A usage error for a path `path` that the checker did not make. The checker clears only a
/// directory that it can show to be its own. Such a directory holds no entry, or its marker is
/// a regular file with the bytes of a marker (`is_marker`). A directory with an empty marker and no other
/// entry is the rest of a stopped write of the marker, and it is a directory of the checker
/// too. A symbolic link is never one, so no delete goes through a link. No file at `path` is
/// no error. `foreignDir` in `lean/Silicon/Source/Certify/Paths.lean` is the same rule.
fn refuse_foreign_folder(path: &Path) -> Result<(), Usage> {
    let failed = |e: io::Error| Usage(format!("{}: {e}", path.display()));
    let refuse = |what: &str, fix: &str| {
        Err(Usage(format!(
            "{}: {what}; remove the {fix}, or give another output prefix",
            path.display()
        )))
    };
    let kind = match fs::symlink_metadata(path) {
        Err(_) if is_missing(path) => return Ok(()),
        Err(e) => return Err(failed(e)),
        Ok(metadata) => metadata.file_type(),
    };
    if kind.is_symlink() {
        return refuse(
            "the path is a symbolic link, and the command removes no file behind a link",
            "link",
        );
    }
    if !kind.is_dir() {
        return refuse(
            "the path is not a directory, and the command removes no file that it did not write",
            "file",
        );
    }
    let entries = fs::read_dir(path).map_err(failed)?.count();
    if entries == 0 {
        return Ok(());
    }
    let marker = path.join(MARKER);
    if fs::symlink_metadata(&marker).is_ok_and(|m| m.file_type().is_file()) {
        let mut text = Vec::new();
        fs::File::open(&marker)
            // One byte more than the longest marker that counts shows a file with more bytes.
            .and_then(|file| file.take(65).read_to_end(&mut text))
            .map_err(failed)?;
        if (text.len() <= 64 && is_marker(&text)) || (text.is_empty() && entries == 1) {
            return Ok(());
        }
    }
    Err(Usage(format!(
        "{}: the directory has content and no marker `{}`, and the command removes no directory \
         that it did not make; remove the directory, or give another output prefix. A directory \
         of a `certify` before the marker needs this one time",
        path.display(),
        MARKER
    )))
}

/// The temp file of an artifact: the path, then `.tmp`.
fn temp(path: &Path) -> PathBuf {
    let mut temp = path.as_os_str().to_owned();
    temp.push(".tmp");
    PathBuf::from(temp)
}

/// Writes `text` to `path.tmp` and renames it, so `path` is never partial. A failure removes
/// the temp file.
fn write_artifact(path: &Path, text: &str) -> Result<(), Usage> {
    let temp = temp(path);
    let _ = fs::remove_file(&temp);
    let written = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)
        .and_then(|mut f| f.write_all(text.as_bytes()))
        .and_then(|()| fs::rename(&temp, path));
    written.map_err(|e| {
        let _ = fs::remove_file(&temp);
        Usage(format!("{}: {e}", path.display()))
    })
}

/// The first line that differs between the reference text and the output text. The lines count
/// from 1, and a missing line shows as `<end>`. `what` names the compared text after the line
/// number, as Lean `Cli.mismatch`: empty for the design.
fn mismatch(reference: &str, got: &str, what: &str) -> String {
    let quote = |line: Option<&str>| line.map_or_else(|| "<end>".to_owned(), |l| format!("`{l}`"));
    let mut refs = reference.split('\n');
    let mut gots = got.split('\n');
    let mut n = 1;
    loop {
        let (r, o) = (refs.next(), gots.next());
        if r != o || r.is_none() {
            return format!(
                "mismatch at line {n}{what}: expected {}, found {}",
                quote(r),
                quote(o)
            );
        }
        n += 1;
    }
}

/// `run` of a source file: one source output line for each source input line of `input`,
/// from the zero state. A bad input line is a usage error after the earlier output lines.
fn run_source(
    files: &Files,
    top: &str,
    budget: &Budgets,
    input: impl BufRead,
    out: &mut impl Write,
) -> Result<Exit, Usage> {
    let c = match checked(files, top, budget)? {
        Ok(c) => c,
        Err((text, exit)) => {
            out.write_all(text.as_bytes())?;
            return Ok(exit);
        }
    };
    let Some(schema) = c.design.schema() else {
        return Ok(defect("the top is not a done instantiation").1);
    };
    if !schema.fits(&c.lowered.design) {
        return Ok(defect("the port schema does not fit the top").1);
    }
    let Ok(top) = top_module(&c.typed) else {
        return Ok(defect("the design has no top module").1);
    };
    let mut sim = match start(&c.typed, Some(files), out)? {
        Ok(sim) => sim,
        Err(exit) => return Ok(exit),
    };
    let lines = for_each_line(input, |number, line| {
        let (values, event) = schema
            .parse_line(line, top)
            .map_err(|e| Usage(format!("input line {number}: {e}")))?;
        let inputs = core_ir::vectors::inputs(top, values)
            .ok_or(Halt::Defect("the inputs do not fit the top"))?;
        out.write_all(
            schema
                .print_line(sim.step(&inputs, &event).values())
                .as_bytes(),
        )
        .map_err(Usage::from)?;
        Ok(())
    });
    match lines {
        Ok(()) => Ok(Exit::Success),
        Err(Halt::Usage(usage)) => Err(usage),
        Err(Halt::Defect(message)) => Ok(defect(message).1),
    }
}

/// The reason a source `run` stops before the end of its input. A source vector that the
/// schema accepts always fits the top, so a misfit is a defect and not a usage error.
enum Halt {
    Usage(Usage),
    Defect(&'static str),
}

impl From<Usage> for Halt {
    fn from(usage: Usage) -> Halt {
        Halt::Usage(usage)
    }
}

/// The line of the first error of a list in position order.
fn first_line<E, C: fmt::Display>(
    files: &Files,
    errors: &[E],
    parts: impl Fn(&E) -> (C, Pos, &String),
) -> Output {
    match errors.first() {
        Some(e) => {
            let (code, pos, message) = parts(e);
            error_line(files, code, pos, message)
        }
        None => (String::new(), Exit::DesignError),
    }
}

/// The line of the first error of a source command, as `silicon-check` prints it. A position
/// in a dependency file prints the path of its file in the map first (section 6.2).
/// A name of a dependency in the message prints with the prefix of its package
/// (`Workspace::expand`).
fn error_line(files: &Files, code: impl fmt::Display, pos: Pos, message: &str) -> Output {
    report_line(
        files.path(pos.file).as_deref(),
        code,
        pos,
        &files.expand(pos.file, message),
    )
}

/// The line of an error with the path `file` of its file in the map, or none for the root file
/// and for the map itself.
fn report_line(file: Option<&str>, code: impl fmt::Display, pos: Pos, message: &str) -> Output {
    let file = file.map_or_else(String::new, |f| format!("{f}:"));
    let line = format!("error[{code}]: {file}{}:{}: {message}\n", pos.line, pos.col);
    (line, Exit::DesignError)
}

fn read_source(file: &Path) -> Result<String, Usage> {
    let bytes = fs::read(file).map_err(|e| Usage(format!("{}: {e}", file.display())))?;
    String::from_utf8(bytes).map_err(|_| Usage(format!("{}: not valid UTF-8", file.display())))
}

/// Reads, parses, and checks `file`, then continues with the parsed and the
/// checked design, or prints the design error.
fn with_design<W: Write>(
    file: &Path,
    out: &mut W,
    then: impl FnOnce(ast::Design, typed::Design, &mut W) -> Result<Exit, Usage>,
) -> Result<Exit, Usage> {
    with_checked(&read_source(file)?, out, then)
}

/// Like `with_design`, but the Lean checker also accepts the same source
/// before `then` runs. A Lean rejection prints the Lean error line and is a
/// design error. With `--no-validate`, stderr says so, so that nobody
/// mistakes the output for a validated one.
fn with_validated_design<W: Write>(
    file: &Path,
    validation: &Validation,
    out: &mut W,
    then: impl FnOnce(ast::Design, typed::Design, &mut W) -> Result<Exit, Usage>,
) -> Result<Exit, Usage> {
    let source = read_source(file)?;
    with_checked(&source, out, |ast, design, out| {
        if validation.no_validate {
            writeln!(io::stderr(), "silicon: not validated")?;
        } else if let Verdict::Rejected(report) = validate(source.as_bytes()).map_err(Usage)? {
            out.write_all(&report)?;
            return Ok(Exit::DesignError);
        }
        then(ast, design, out)
    })
}

fn with_checked<W: Write>(
    source: &str,
    out: &mut W,
    then: impl FnOnce(ast::Design, typed::Design, &mut W) -> Result<Exit, Usage>,
) -> Result<Exit, Usage> {
    report(
        parse(source).and_then(|ast| check(&ast).map(|design| (ast, design))),
        out,
        |(ast, design), out| then(ast, design, out),
    )
}

/// Continues with the value, or prints the design error.
fn report<T, W: Write>(
    result: Result<T, Diagnostic>,
    out: &mut W,
    then: impl FnOnce(T, &mut W) -> Result<Exit, Usage>,
) -> Result<Exit, Usage> {
    match result {
        Ok(value) => then(value, out),
        Err(diagnostic) => {
            writeln!(out, "{diagnostic}")?;
            Ok(Exit::DesignError)
        }
    }
}

fn top_module(design: &typed::Design) -> Result<&typed::Module, Usage> {
    design
        .modules()
        .get(design.top().index())
        .ok_or_else(|| Usage("internal error: the design has no top module".to_owned()))
}

/// Calls `then` with the number and the text of each line of `input`. LF alone ends a line
/// (spec section 6.4.3), so a CR stays in the line and the parser rejects it. `lines` would
/// remove a CR before an LF.
fn for_each_line<E: From<Usage>>(
    input: impl BufRead,
    mut then: impl FnMut(usize, &str) -> Result<(), E>,
) -> Result<(), E> {
    for (number, line) in input.split(b'\n').enumerate() {
        let line = line.map_err(Usage::from)?;
        let line = String::from_utf8(line)
            .map_err(|_| Usage(format!("input line {}: not valid UTF-8", number + 1)))?;
        then(number + 1, &line)?;
    }
    Ok(())
}

/// The simulation of `design` from the zero state. A design with an extern has none: its `E014`
/// line goes to `out`, with the exit code of a design error (core IR spec, section 6.4.3). A
/// source design gives its `files`: the line then names the file of an extern of a dependency,
/// as each source error does (front-end spec, section 8).
fn start<'d>(
    design: &'d typed::Design,
    files: Option<&Files>,
    out: &mut impl Write,
) -> Result<Result<Sim<'d>, Exit>, Usage> {
    match Sim::new(design) {
        Ok(sim) => Ok(Ok(sim)),
        Err(e) => {
            let pos = Pos {
                file: usize::try_from(e.span.file).unwrap_or(usize::MAX),
                line: usize::try_from(e.span.line).unwrap_or(usize::MAX),
                col: usize::try_from(e.span.col).unwrap_or(usize::MAX),
            };
            let file = files.and_then(|files| files.path(pos.file));
            let (line, exit) = report_line(file.as_deref(), e.code, pos, &e.message);
            out.write_all(line.as_bytes())?;
            Ok(Err(exit))
        }
    }
}

fn simulate(
    design: &typed::Design,
    input: impl BufRead,
    out: &mut impl Write,
) -> Result<Exit, Usage> {
    let top = top_module(design)?;
    let mut sim = match start(design, None, out)? {
        Ok(sim) => sim,
        Err(exit) => return Ok(exit),
    };
    for_each_line::<Usage>(input, |number, line| {
        let (inputs, event) =
            parse_input(line, top).map_err(|e| Usage(format!("input line {number}: {e}")))?;
        out.write_all(print_output(top, &sim.step(&inputs, &event)).as_bytes())?;
        Ok(())
    })?;
    Ok(Exit::Success)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The folder of a test, removed when the test ends.
    struct Folder(PathBuf);

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// A folder with the artifacts of an earlier build.
    fn artifacts(name: &str) -> io::Result<(Folder, Artifacts)> {
        let dir =
            std::env::temp_dir().join(format!("silicon-finish-{}-{name}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let artifacts = Artifacts::of(&dir.join("x")).map_err(|u| io::Error::other(u.0))?;
        fs::write(&artifacts.sil, "sil")?;
        fs::write(&artifacts.sv, "old")?;
        Ok((Folder(dir), artifacts))
    }

    /// The Verilog of a design without a memory.
    fn design(text: &str) -> Verilog {
        Verilog {
            design: text.to_owned(),
            names: String::new(),
            models: None,
        }
    }

    #[test]
    fn a_design_with_a_memory_writes_the_models_next_to_the_design() -> io::Result<()> {
        let (_folder, a) = artifacts("models")?;
        let verilog = Verilog {
            design: "top".to_owned(),
            names: "map".to_owned(),
            models: Some("mem".to_owned()),
        };
        finish(
            Ok(Elaborated::Accepted),
            &a,
            || Ok(Ok(verilog)),
            &mut Vec::new(),
        )
        .map_err(|u| io::Error::other(u.0))?;
        assert_eq!(fs::read_to_string(&a.sv)?, "top");
        assert_eq!(fs::read_to_string(&a.models)?, "mem");
        assert_eq!(fs::read_to_string(&a.svnames)?, "map");
        Ok(())
    }

    /// A backend failure after `PREFIX.sil` and `PREFIX.names` removes them and each directory
    /// that the build made. A directory that it did not make stays, also when it is empty.
    #[test]
    fn a_backend_failure_removes_the_folders_that_the_build_made() -> io::Result<()> {
        let dir = std::env::temp_dir().join(format!("silicon-folders-{}", std::process::id()));
        fs::create_dir_all(dir.join("kept"))?;
        let _folder = Folder(dir.clone());
        for prefix in ["a/b/x", "kept/x"] {
            let mut a = Artifacts::of(&dir.join(prefix)).map_err(|u| io::Error::other(u.0))?;
            a.make_folders().map_err(|u| io::Error::other(u.0))?;
            fs::write(&a.sil, "sil")?;
            fs::write(&a.names, "names")?;
            assert!(emit(no_firtool, &a, "not validated\n").is_err());
            assert!(a.paths().iter().all(|path| !path.exists()), "{prefix}");
        }
        assert!(!dir.join("a").exists());
        assert!(dir.join("kept").is_dir());
        Ok(())
    }

    /// A backend that fails as a missing `firtool` does.
    fn no_firtool() -> Result<Result<Verilog, Output>, Usage> {
        Err(Usage("cannot run `firtool`".to_owned()))
    }

    #[test]
    fn the_budgets_become_the_flags_of_the_checker() {
        let budgets = Budgets {
            syntax_depth: 100,
            fuel: 161,
            depth: 50,
        };
        let flags = ["--syntax-depth", "100", "--fuel", "161", "--depth", "50"];
        assert_eq!(budgets.flags(), flags.map(String::from));
    }

    #[test]
    fn a_defect_of_the_evaluator_is_a_defect_without_output() {
        let output = abort(
            &Files::from(String::new()),
            elab::Abort::Defect("a walk is still open".to_owned()),
        );
        assert!(matches!(output, Ok((out, Exit::Defect)) if out.is_empty()));
    }

    #[test]
    fn a_lean_rejection_is_a_defect_without_artifacts() -> io::Result<()> {
        let (_folder, a) = artifacts("defect")?;
        let mut err = Vec::new();
        let verdict = Ok(Elaborated::Defect(b"mismatch at line 1: x\n".to_vec()));
        let output = finish(verdict, &a, || Ok(Ok(design("new"))), &mut err)
            .map_err(|u| io::Error::other(u.0))?;
        assert_eq!(output, (String::new(), Exit::Defect));
        assert!(!a.sil.exists() && !a.sv.exists());
        assert_eq!(
            String::from_utf8_lossy(&err),
            "silicon: defect of the front end: Lean disagrees: mismatch at line 1: x\n"
        );
        Ok(())
    }

    #[test]
    fn a_checker_failure_is_a_usage_error_without_artifacts() -> io::Result<()> {
        let (_folder, a) = artifacts("failure")?;
        let mut err = Vec::new();
        let Err(Usage(message)) = finish(
            Err("no checker".to_owned()),
            &a,
            || Ok(Ok(design("new"))),
            &mut err,
        ) else {
            return Err(io::Error::other("expected a usage error"));
        };
        assert_eq!(message, "no checker");
        assert!(!a.sil.exists() && !a.sv.exists());
        Ok(())
    }

    /// A folder at the final path makes the rename fail.
    #[test]
    fn a_failed_write_leaves_no_sv_and_no_temp_file() -> io::Result<()> {
        let (_folder, a) = artifacts("rename")?;
        fs::remove_file(&a.sv)?;
        fs::create_dir_all(a.sv.join("inner"))?;
        let result = finish(
            Ok(Elaborated::Accepted),
            &a,
            || Ok(Ok(design("new"))),
            &mut Vec::new(),
        );
        assert!(result.is_err());
        assert!(!a.sil.exists() && !a.sv.with_extension("sv.tmp").exists());
        assert!(a.sv.is_dir(), "only the folder of the test remains");
        Ok(())
    }

    #[test]
    fn an_accepted_design_writes_the_verilog() -> io::Result<()> {
        let (_folder, a) = artifacts("accepted")?;
        let output = finish(
            Ok(Elaborated::Accepted),
            &a,
            || Ok(Ok(design("new"))),
            &mut Vec::new(),
        )
        .map_err(|u| io::Error::other(u.0))?;
        assert_eq!(output, ("validated\n".to_owned(), Exit::Success));
        assert_eq!(fs::read_to_string(&a.sv)?, "new");
        assert!(a.sil.exists());
        Ok(())
    }

    /// The backend runs after the verdict, so a missing tool cannot hide a disagreement of Lean.
    #[test]
    fn a_lean_disagreement_wins_over_a_backend_failure() -> io::Result<()> {
        let (_folder, a) = artifacts("order")?;
        let verdict = Ok(Elaborated::Defect(b"mismatch at line 1: x\n".to_vec()));
        let output =
            finish(verdict, &a, no_firtool, &mut Vec::new()).map_err(|u| io::Error::other(u.0))?;
        assert_eq!(output, (String::new(), Exit::Defect));
        assert!(!a.sil.exists() && !a.sv.exists());
        Ok(())
    }

    #[test]
    fn a_backend_failure_after_acceptance_removes_both_artifacts() -> io::Result<()> {
        let (_folder, a) = artifacts("backend")?;
        let result = finish(Ok(Elaborated::Accepted), &a, no_firtool, &mut Vec::new());
        let Err(Usage(message)) = result else {
            return Err(io::Error::other("expected a usage error"));
        };
        assert!(message.contains("firtool"), "{message}");
        assert!(!a.sil.exists() && !a.sv.exists());
        Ok(())
    }
}
