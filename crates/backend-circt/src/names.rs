// SPDX-License-Identifier: Apache-2.0
//! The names that the lowering and the oracles make for MLIR (spec section
//! 3.4). A backend name is a kind and its arguments, joined by `$$`. No core
//! name contains `$$`, so no backend name equals a core name. Each name has
//! one builder here, so a change of the form touches one file.
//!
//! This module also holds the reserved words of the Verilog export. The
//! output keeps a core name that is such a word: the export gets the
//! placeholder `kw$$<word>`, and the word comes back into its text.

use std::borrow::Cow;

#[cfg(test)]
mod verilator;

/// The reader of the names of a lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    /// The MLIR of spec section 7.3, which keeps each core name.
    Mlir,
    /// The MLIR that `firtool` exports. A reserved word is a placeholder
    /// there, and [`restore`] puts the word back into the Verilog.
    Verilog,
}

impl Target {
    /// The MLIR name of the core name `name` of a module, an extern, a
    /// port, an instance, or a memory.
    pub(crate) fn name(self, name: &str) -> Cow<'_, str> {
        match self {
            Target::Verilog if is_reserved(name) => Cow::Owned(backend(PLACEHOLDER, &[name])),
            Target::Mlir | Target::Verilog => Cow::Borrowed(name),
        }
    }

    /// The attribute text of an instance with the MLIR name `name`. For the
    /// export, it fixes the name before `firtool` names its own wires, so a
    /// wire of `firtool` never takes the name of an instance.
    pub(crate) fn instance_attribute(self, name: &str) -> String {
        match self {
            Target::Mlir => String::new(),
            Target::Verilog => format!(" {{hw.verilogName = \"{name}\"}}"),
        }
    }
}

/// The kind of the placeholder of a reserved word (spec section 3.4).
const PLACEHOLDER: &str = "kw";

/// The keywords of IEEE 1800-2017, annex B, with one space between two
/// words. Such a word is a name in the Verilog only as an escaped identifier.
const KEYWORDS: &str = "\
    accept_on alias always always_comb always_ff always_latch and assert assign assume \
    automatic before begin bind bins binsof bit break buf bufif0 bufif1 byte case casex \
    casez cell chandle checker class clocking cmos config const constraint context continue \
    cover covergroup coverpoint cross deassign default defparam design disable dist do edge \
    else end endcase endchecker endclass endclocking endconfig endfunction endgenerate \
    endgroup endinterface endmodule endpackage endprimitive endprogram endproperty \
    endsequence endspecify endtable endtask enum event eventually expect export extends \
    extern final first_match for force foreach forever fork forkjoin function generate \
    genvar global highz0 highz1 if iff ifnone ignore_bins illegal_bins implements implies \
    import incdir include initial inout input inside instance int integer interconnect \
    interface intersect join join_any join_none large let liblist library local localparam \
    logic longint macromodule matches medium modport module nand negedge nettype new \
    nexttime nmos nor noshowcancelled not notif0 notif1 null or output package packed \
    parameter pmos posedge primitive priority program property protected pull0 pull1 \
    pulldown pullup pulsestyle_ondetect pulsestyle_onevent pure rand randc randcase \
    randsequence rcmos real realtime ref reg reject_on release repeat restrict return rnmos \
    rpmos rtran rtranif0 rtranif1 s_always s_eventually s_nexttime s_until s_until_with \
    scalared sequence shortint shortreal showcancelled signed small soft solve specify \
    specparam static string strong strong0 strong1 struct super supply0 supply1 \
    sync_accept_on sync_reject_on table tagged task this throughout time timeprecision \
    timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior trireg type typedef union \
    unique unique0 unsigned until until_with untyped use uwire var vectored virtual void \
    wait wait_order wand weak weak0 weak1 while wildcard wire with within wor xnor xor";

/// The version of `firtool` that [`FIRTOOL_WORDS`] follows. A test compares
/// it with the tool of the development shell.
#[cfg(test)]
const FIRTOOL_VERSION: &str = "firtool-1.160.0";

/// The other reserved words of `firtool`. They are the words of
/// `lib/Dialect/SV/ReservedWords.def` of CIRCT 1.160 that are not in
/// [`KEYWORDS`]: words of Verilog-A and names of macros. `firtool` renames
/// such a name, and the Verilog standard accepts it as a simple identifier.
const FIRTOOL_WORDS: &str = "\
    ENABLE_INITIAL_REG_ INIT_RANDOM INIT_RANDOM_PROLOG_ PRINTF_COND PRINTF_COND_ RANDOM \
    RANDOMIZE RANDOMIZE_DELAY RANDOMIZE_GARBAGE_ASSIGN RANDOMIZE_INVALID_ASSIGN \
    RANDOMIZE_MEM_INIT RANDOMIZE_REG_INIT STOP_COND STOP_COND_ SYNTHESIS VCS attribute \
    endattribute initvar strength";

/// True if `list` holds the word `name`.
fn holds(list: &str, name: &str) -> bool {
    list.split(' ').any(|word| word == name)
}

/// True if `name` is a keyword of the Verilog standard or a word that
/// `firtool` renames.
fn is_reserved(name: &str) -> bool {
    holds(KEYWORDS, name) || holds(FIRTOOL_WORDS, name)
}

/// A character of a simple identifier of the Verilog standard.
fn is_identifier(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$'
}

/// The identifier of the core name `name` in the Verilog of a design: the
/// escaped identifier `\<name>` for a keyword of the Verilog standard, else
/// the name itself (spec section 7.3). Each tool of the repository that
/// names a port, an instance, a memory, or a module in the Verilog takes it
/// from here. An escaped identifier ends at the next space, which is not a
/// part of the name.
#[must_use]
pub fn verilog(name: &str) -> Cow<'_, str> {
    if holds(KEYWORDS, name) {
        Cow::Owned(format!("\\{name}"))
    } else {
        Cow::Borrowed(name)
    }
}

/// The simple identifiers of `text`, and the names of escaped identifiers
/// without their `\`.
pub(crate) fn identifiers(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c| !is_identifier(c))
        .filter(|word| !word.is_empty())
}

/// The Verilog `text` of `firtool` with each reserved word back in the
/// place of its placeholder. A keyword becomes an escaped identifier, which
/// a space ends, and it is the same name for each reader of the Verilog.
/// Only a whole identifier is a placeholder, so a wire that `firtool` names
/// after an instance with a placeholder keeps its name.
pub(crate) fn restore(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(is_identifier) {
        let (before, tail) = rest.split_at(start);
        let end = tail.find(|c| !is_identifier(c)).unwrap_or(tail.len());
        let (token, after) = tail.split_at(end);
        out.push_str(before);
        let word = token
            .strip_prefix(PLACEHOLDER)
            .and_then(|t| t.strip_prefix("$$"))
            .filter(|word| is_reserved(word));
        match word.map(verilog) {
            // The space ends an escaped identifier.
            Some(name) if name.starts_with('\\') => {
                out.push_str(&name);
                out.push(' ');
            }
            Some(name) => out.push_str(&name),
            None => out.push_str(token),
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Joins a kind and its arguments.
fn backend(kind: &str, args: &[&str]) -> String {
    std::iter::once(kind)
        .chain(args.iter().copied())
        .collect::<Vec<_>>()
        .join("$$")
}

/// The name of the register of the core register `name`.
#[must_use]
pub fn register(name: &str) -> String {
    backend("reg", &[name])
}

/// The name of the register of a memory model (spec section 7.3).
#[must_use]
pub fn memory_register() -> String {
    backend("reg", &["mem"])
}

/// The name of the stand-in register of the port `port` of the black box
/// `black_box` (spec section 8.1).
#[must_use]
pub fn stand_in_register(black_box: &str, port: &str) -> String {
    backend("reg", &[black_box, port])
}

/// The name of the memory module of `config`.
pub(crate) fn memory_module(config: &crate::MemConfig) -> String {
    let configuration = format!(
        "{}x{}_r{}w{}",
        config.depth, config.width, config.reads, config.writes
    );
    backend("mem", &[&configuration])
}

/// True if `name` is a memory module and not a user module or extern.
#[must_use]
pub fn is_memory_module(name: &str) -> bool {
    name.starts_with("mem$$")
}

/// The name of the LEC wrapper of the top module `top` (spec section 8.1).
#[must_use]
pub fn lec_wrapper(top: &str) -> String {
    backend("lec", &[top])
}

/// The name of the clock port that the edge gate of LEC gives the top module
/// (spec section 8.1).
#[must_use]
pub fn lec_clock() -> String {
    backend("clk", &["lec"])
}

/// The name of the `arcilator` testbench of the top module `top` (spec
/// section 8.2).
#[must_use]
pub fn diff_entry(top: &str) -> String {
    backend("diff", &[top])
}

#[cfg(test)]
mod tests {
    use std::error::Error;
    use std::fmt::Write as _;

    use core_ir::check::check;
    use core_ir::text::{is_keyword, parse};

    use super::*;

    #[test]
    fn the_word_lists_hold_each_word_once() {
        let words: Vec<&str> = KEYWORDS
            .split(' ')
            .chain(FIRTOOL_WORDS.split(' '))
            .collect();
        let unique: std::collections::BTreeSet<&str> = words.iter().copied().collect();
        assert_eq!((words.len(), unique.len()), (268, 268));
        assert!(
            words
                .iter()
                .all(|w| !w.is_empty() && w.chars().all(is_identifier))
        );
    }

    #[test]
    fn only_a_reserved_word_gets_a_placeholder_and_only_for_the_export() {
        assert_eq!(Target::Verilog.name("byte"), "kw$$byte");
        assert_eq!(Target::Verilog.name("VCS"), "kw$$VCS");
        assert_eq!(Target::Verilog.name("Byte"), "Byte");
        assert_eq!(Target::Verilog.name("p$byte"), "p$byte");
        assert_eq!(Target::Mlir.name("byte"), "byte");
    }

    #[test]
    fn restore_gives_a_keyword_as_an_escaped_identifier() {
        let verilog = "module kw$$byte(\n  input [7:0] kw$$edge,\n  output kw$$VCS\n);\n  \
                       wire _kw$$end_q;\n  kw$$end kw$$begin (.kw$$case(kw$$edge[0]));\n";
        let restored = "module \\byte (\n  input [7:0] \\edge ,\n  output VCS\n);\n  \
                        wire _kw$$end_q;\n  \\end  \\begin  (.\\case (\\edge [0]));\n";
        assert_eq!(restore(verilog), restored);
    }

    #[test]
    fn restore_keeps_a_text_without_a_placeholder() {
        for verilog in ["", "module m;\nendmodule\n", "kw$$x kw$ kw$$ é kw$$byte_0"] {
            assert_eq!(restore(verilog), verilog);
        }
    }

    /// `firtool` keeps each placeholder. Thus each reserved word that the
    /// core IR accepts as a name is a port of the Verilog.
    #[test]
    fn each_reserved_word_is_a_port_of_the_verilog() -> Result<(), Box<dyn Error>> {
        let words = KEYWORDS.split(' ').chain(FIRTOOL_WORDS.split(' '));
        let words: Vec<&str> = words.filter(|word| !is_keyword(word)).collect();
        let mut ports = String::new();
        let mut lets = String::new();
        let mut last = String::new();
        for (i, word) in words.iter().enumerate() {
            let _ = write!(ports, " (input {word} (bits 1))");
            if i == 0 {
                last = (*word).to_owned();
            } else {
                let _ = write!(lets, " (let t{i} (bits 1) (xor {last} {word}))");
                last = format!("t{i}");
            }
        }
        let src =
            format!("(design m (module m{ports} (output y (bits 1)){lets} (assign y {last})))");
        let design = check(&parse(&src).map_err(|d| d.to_string())?).map_err(|d| d.to_string())?;
        let verilog = crate::design_verilog(&design)?;
        for word in words {
            let port = if holds(KEYWORDS, word) {
                format!(" \\{word} ,\n")
            } else {
                format!(" {word},\n")
            };
            assert!(verilog.contains(&port), "{word}\n{verilog}");
        }
        assert!(!verilog.contains("kw$$"), "{verilog}");
        Ok(())
    }
}
