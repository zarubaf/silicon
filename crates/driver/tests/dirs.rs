// SPDX-License-Identifier: Apache-2.0
//! Root directories and package directories (ADR 0051, front-end spec section 11.6, F83) in
//! both front ends. The source suites cannot hold a root directory, so these tests run both
//! binaries on folders under the test folder of cargo. Each broken rule of the discovery is a
//! usage error with exit code 2 in both, and the texts can differ.

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use testkit::bins;
use testkit::spawn::spawn;

type Test = Result<(), Box<dyn std::error::Error>>;

/// The entries of a folder for `tree`: paths and their bytes.
type Files<'a> = Vec<(&'a [u8], &'a [u8])>;

/// A module that elaborates with the top `Counter(4)`.
const COUNTER: &[u8] = b"module Counter(comptime W: Nat) {\n  input i: UInt[W];\n  \
    output q: UInt[W];\n  reg r: UInt[W] = 0;\n  r := r +% i;\n  q := r;\n}\n";

/// A module with an `S003` on line 2.
const BAD: &[u8] = b"module M() domains() {\n    let x = missing;\n}\n";

/// The front ends: the Rust `silicon` and the Lean `silicon-check`.
fn front_ends() -> [(&'static str, Command); 2] {
    [
        (
            "silicon",
            bins::silicon(Path::new(env!("CARGO_BIN_EXE_silicon"))),
        ),
        ("silicon-check", Command::new(bins::silicon_check())),
    ]
}

/// A fresh folder of the test `name` with the files `files`. A path that ends with `/` is a
/// folder, and a path that starts with `@` is a link to the text after the `=` of the entry.
fn tree(name: &str, files: &[(&[u8], &[u8])]) -> std::io::Result<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("dirs-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    for (path, bytes) in files {
        let p = dir.join(OsStr::from_bytes(path));
        if path.ends_with(b"/") {
            std::fs::create_dir_all(&p)?;
            continue;
        }
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent)?;
        }
        if let Some(target) = bytes.strip_prefix(b"->") {
            std::os::unix::fs::symlink(OsStr::from_bytes(target), &p)?;
        } else {
            std::fs::write(&p, bytes)?;
        }
    }
    Ok(dir)
}

/// An entry of `tree`: a path and its bytes.
fn e<'a>(path: &'a [u8], bytes: &'a [u8]) -> (&'a [u8], &'a [u8]) {
    (path, bytes)
}

/// The outputs of `args` in both front ends, in the folder `dir`.
fn run_both(dir: &Path, args: &[&str]) -> std::io::Result<[(&'static str, Output); 2]> {
    let [(a, mut rust), (b, mut lean)] = front_ends();
    let run = |c: &mut Command| spawn(c.current_dir(dir).args(args), "");
    Ok([(a, run(&mut rust)?), (b, run(&mut lean)?)])
}

fn text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Both front ends give the same stdout and the exit code `code`. Returns the stdout.
fn same(dir: &Path, args: &[&str], code: i32) -> Result<String, String> {
    let [(_, rust), (_, lean)] = run_both(dir, args).map_err(|e| e.to_string())?;
    let both = (
        (text(&rust), rust.status.code()),
        (text(&lean), lean.status.code()),
    );
    if both.0 != both.1 || both.0.1 != Some(code) {
        return Err(format!("{args:?}: {both:?}"));
    }
    Ok(both.0.0)
}

/// Both front ends exit 2 with no output on `args`, and their stderr holds the text `why`.
fn usage(dir: &Path, args: &[&str], why: &str) -> Test {
    for (name, out) in run_both(dir, args)? {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name} {args:?}: {stderr}"
        );
        assert!(stderr.contains(why), "{name} {args:?}: {stderr}");
    }
    Ok(())
}

/// The digest of a directory with the one member `name` with the bytes `bytes`.
fn listing_digest(name: &str, bytes: &[u8]) -> String {
    package::sha256::hex(&package::sha256::hash(&package::listing(&[(name, bytes)])))
}

/// A map of one package `p` at the path `path` with the digest `digest`.
fn map(path: &str, digest: &str) -> String {
    format!(
        "(deps\n  (root (aliases (p 0)))\n  (package 0 \"p\" \"1.0.0\" \"path+p\" {digest} \
         \"{path}\" (aliases)))\n"
    )
}

/// A root directory elaborates as its member, with and without the last `/`. Only the path of an
/// error line, of a record, and of the name map names the member.
#[test]
fn a_root_directory_elaborates_as_its_member() -> Test {
    let dir = tree(
        "root",
        &[(b"top/counter.si", COUNTER), (b"bad/bad.si", BAD)],
    )?;
    let top = ["--top", "Counter(4)"];
    let file = same(&dir, &["elab", "top/counter.si", top[0], top[1]], 0)?;
    for root in ["top/", "top"] {
        assert_eq!(same(&dir, &["elab", root, top[0], top[1]], 0)?, file);
        assert_eq!(
            same(&dir, &["cost", root, top[0], top[1]], 0)?,
            same(&dir, &["cost", "top/counter.si", top[0], top[1]], 0)?
        );
        let names = same(&dir, &["names", root, top[0], top[1]], 0)?;
        assert_eq!(
            names,
            "(module Counter$4 root Counter ((int 4)) \"counter.si\" 1 1)\n"
        );
    }
    let error = same(&dir, &["elab", "bad/", "--top", "M()"], 1)?;
    assert!(error.starts_with("error[S003]: bad.si:2:13: "), "{error}");
    Ok(())
}

/// A record of a root directory names its member (section 6.2, F83).
#[test]
fn a_record_of_a_root_directory_names_its_member() -> Test {
    let src = b"module M() domains() {\n    diagnostic(\"x\", 1);\n}\n";
    let dir = tree("record", &[(b"top/m.si", src)])?;
    let out = same(&dir, &["observe", "top/", "--top", "M()"], 0)?;
    assert_eq!(
        out,
        "(record (file \"m.si\") 2 5 M () (string \"x\") (int 1))\n"
    );
    Ok(())
}

/// A package directory: its digest is the digest of its listing, and an error in its member
/// names the path of the entry and the name of the member.
#[test]
fn a_package_directory_has_the_digest_of_its_listing() -> Test {
    let good = listing_digest("m.si", BAD);
    let root = b"import p as q;\nmodule T() domains() {\n}\n";
    let dir = tree(
        "package",
        &[
            (b"root.si", root),
            (b"p/m.si", BAD),
            (b"good.deps", map("p/", &good).as_bytes()),
            (b"wrong.deps", map("p/", &"0".repeat(64)).as_bytes()),
        ],
    )?;
    let error = same(
        &dir,
        &["elab", "root.si", "--top", "T()", "--deps", "good.deps"],
        1,
    )?;
    assert!(error.starts_with("error[S003]: p/m.si:2:13: "), "{error}");
    let wrong = same(&dir, &["parse", "root.si", "--deps", "wrong.deps"], 1)?;
    assert_eq!(
        wrong,
        format!(
            "error[S023]: 3:35: the files of `p/` have the digest {good}, but the map gives {}; \
             lock the packages again, or restore the files\n",
            "0".repeat(64)
        )
    );
    Ok(())
}

/// Entries that do not count change neither the digest nor the output, whatever the order in
/// which the files come into being (rules 1, 5, and 7).
#[test]
fn entries_that_do_not_count_change_nothing() -> Test {
    let extra: [(&[u8], &[u8]); 8] = [
        (b"p/.#m.si", b"x"),
        (b"p/_draft.si", b"x"),
        (b"p/README.md", b"x"),
        (b"p/docs/notes.md", b"x"),
        (b"p/docs/_old/a.si", b"x"),
        (b"p/.git/x.si", b"x"),
        (b"p/_lib/y.si", b"x"),
        (b"p/zz.txt", b"x"),
    ];
    let digest = listing_digest("m.si", COUNTER);
    let deps = map("p/", &digest);
    let root = b"import p as q;\nmodule T() domains() {\n}\n";
    let mut first: Files = vec![e(b"p/m.si", COUNTER)];
    first.extend(extra);
    let mut last: Files = extra.iter().rev().copied().collect();
    last.push(e(b"p/m.si", COUNTER));
    for (name, files) in [("order-a", first), ("order-b", last)] {
        let mut files = files;
        files.push(e(b"root.si", root));
        files.push(e(b"deps.map", deps.as_bytes()));
        let dir = tree(name, &files)?;
        same(&dir, &["parse", "root.si", "--deps", "deps.map"], 0)?;
        same(&dir, &["parse", "p/"], 0)?;
    }
    Ok(())
}

/// Each broken rule of the discovery is a usage error in both front ends, for a root directory
/// and for a package directory (section 11.6, rules 3, 4, 6, 7, 8, and 10).
/// The cases of the rules of the discovery: a name, the files of the folder, and the text that
/// stderr holds. `long` is the path of a member with a stem of 65 bytes. These are the cases of
/// rule 3, then those of `tree_cases`.
fn rule_cases(long: &str) -> Vec<(&'static str, Files<'_>, String)> {
    let name = |n: &str| {
        format!(
            "{n}` is not a member name: use lowercase letters, digits, `_`, and `.si`, and no \
             keyword, `std`, or `lib` (rule 3)"
        )
    };
    let long_name = format!("{}.si", "a".repeat(65));
    let mut cases = vec![
        (
            "upper",
            vec![e(b"d/Alu.si", COUNTER)],
            name("d/Alu.si: `Alu.si"),
        ),
        (
            "upper-ext",
            vec![e(b"d/alu.SI", COUNTER)],
            name("d/alu.SI: `alu.SI"),
        ),
        (
            "dash",
            vec![e(b"d/csr-file.si", COUNTER)],
            name("`csr-file.si"),
        ),
        ("lib", vec![e(b"d/lib.si", COUNTER)], name("`lib.si")),
        ("keyword", vec![e(b"d/fn.si", COUNTER)], name("`fn.si")),
        ("std", vec![e(b"d/std.si", COUNTER)], name("`std.si")),
        (
            "long",
            vec![e(long.as_bytes(), COUNTER)],
            name(&format!("`{long_name}")),
        ),
        (
            "utf8-member",
            vec![e(b"d/a\xff.si", COUNTER)],
            name("d/a\u{fffd}.si: `a\u{fffd}.si"),
        ),
    ];
    cases.extend(tree_cases());
    cases
}

/// The cases of the rules 4, 6, 7, 8, and 10 of the discovery, as `rule_cases`.
fn tree_cases() -> Vec<(&'static str, Files<'static>, String)> {
    let not_file = "a member is not a regular file (rule 4); make it a file, or rename it without \
                    `.si`";
    let link = "a package directory holds a link (rule 6); remove the link, or copy its target \
                into the directory";
    let nested = "a subdirectory of a package directory holds a `.si` file (rule 7); move the \
                  file out of the package directory, or start its name with `_`";
    let none = "d/: the directory has no member (rule 8); add a `.si` file to it".to_owned();
    let bad_name = "the name is not valid UTF-8 (rule 10); rename the entry";
    let at = |p: &str, why: &str| format!("{p}: {why}");
    vec![
        (
            "sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/sub/x.si", COUNTER)],
            at("d/sub/x.si", nested),
        ),
        (
            "deep",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/deep/x.SI", COUNTER)],
            at("d/docs/deep/x.SI", nested),
        ),
        (
            "order",
            vec![
                e(b"d/m.si", COUNTER),
                e(b"d/a/z.si", COUNTER),
                e(b"d/a/deep/x.si", COUNTER),
            ],
            at("d/a/deep/x.si", nested),
        ),
        (
            "link-file",
            vec![e(b"d/m.si", COUNTER), e(b"d/a.si", b"->m.si")],
            at("d/a.si", link),
        ),
        (
            "link-dir",
            vec![e(b"d/m.si", COUNTER), e(b"d/x", b"->..")],
            at("d/x", link),
        ),
        (
            "link-sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/up", b"->..")],
            at("d/docs/up", link),
        ),
        ("empty", vec![e(b"d/", b"")], none.clone()),
        ("readme", vec![e(b"d/README.md", b"x")], none),
        (
            "utf8-other",
            vec![e(b"d/m.si", COUNTER), e(b"d/n\xff.txt", b"x")],
            at("d/n\u{fffd}.txt", bad_name),
        ),
        (
            "utf8-sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/n\xff.md", b"x")],
            at("d/docs/n\u{fffd}.md", bad_name),
        ),
        (
            "dir-member",
            vec![e(b"d/m.si", COUNTER), e(b"d/x.si/", b"")],
            at("d/x.si", not_file),
        ),
        (
            "content",
            vec![e(b"d/m.si", b"\xff\xfe")],
            at(
                "d/m.si",
                "a member is not valid UTF-8 (rule 10); save the file as UTF-8",
            ),
        ),
        ("missing", vec![e(b"e/m.si", COUNTER)], String::new()),
    ]
}

#[test]
fn a_broken_rule_of_the_discovery_is_a_usage_error() -> Test {
    let long = format!("d/{}.si", "a".repeat(65));
    let cases = rule_cases(&long);
    let root = b"import p as q;\nmodule T() domains() {\n}\n";
    let deps = map("d/", &"0".repeat(64));
    for (case, files, why) in cases {
        let mut files = files;
        files.push(e(b"root.si", root));
        files.push(e(b"deps.map", deps.as_bytes()));
        let dir = tree(&format!("rule-{case}"), &files)?;
        usage(&dir, &["parse", "d/"], &why)?;
        usage(&dir, &["elab", "d/", "--top", "Counter(4)"], &why)?;
        usage(&dir, &["parse", "root.si", "--deps", "deps.map"], &why)?;
    }
    let dir = tree("rule-file", &[(b"m.si", COUNTER)])?;
    usage(&dir, &["parse", "m.si/"], "")?;
    usage(&dir, &["parse", "none/"], "")?;
    Ok(())
}

/// `build` of a root directory without `--out` writes its artifacts next to the directory
/// (section 8.1, F83), and an output path under a package directory meets an input.
#[test]
fn build_writes_a_root_directory_next_to_it() -> Test {
    let digest = listing_digest("m.si", COUNTER);
    let root = b"import p as q;\nmodule T() domains() {\n}\n";
    let dir = tree(
        "build",
        &[
            (b"top/counter.si", COUNTER),
            (b"root.si", root),
            (b"p/m.si", COUNTER),
            (b"deps.map", map("p/", &digest).as_bytes()),
        ],
    )?;
    let [(_, mut rust), _] = front_ends();
    let out = spawn(
        rust.current_dir(&dir)
            .args(["build", "top/", "--top", "Counter(4)"]),
        "",
    )?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0)),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(dir.join("top.sil").is_file() && dir.join("top.names").is_file());
    let entries = std::fs::read_dir(dir.join("top"))?.count();
    assert_eq!(entries, 1);
    let [(_, mut rust), _] = front_ends();
    let out = spawn(
        rust.current_dir(&dir).args([
            "build", "root.si", "--top", "T()", "--deps", "deps.map", "--out", "p/out",
        ]),
        "",
    )?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
    assert!(!dir.join("p/out.sil").exists());
    Ok(())
}

/// A member with a struct, an enum, and modules, the package `one` of the source suites.
const CFG: &[u8] = include_bytes!("../../../tests/source/packages/one_member/cfg.si");

/// A root that uses each item of `CFG` through the alias `a`.
const USES_CFG: &[u8] = b"import p as a;\nmodule T() domains() {\n    input x: UInt[4];\n    \
    output y: UInt[4];\n    instance p = a::Leaf(5);\n    instance w = a::Wide(a::Cfg(5));\n    \
    instance g = a::Gate(a::Mode::On);\n    diagnostic(\"cfg\", a::Cfg(8));\n    p.a := x;\n    \
    w.a := p.q;\n    g.a := w.q;\n    y := g.q;\n}\n";

/// A design with a package directory elaborates the same in both front ends: `elab`, `names`,
/// `observe`, and `cost`. A struct and an enum of the member serialize with its stem, and a
/// record and the name map name the member by its path (section 7.1, F83).
#[test]
fn a_design_with_a_package_directory_agrees() -> Test {
    let digest = listing_digest("cfg.si", CFG);
    let dir = tree(
        "package-ok",
        &[
            (b"p/cfg.si", CFG),
            (b"root.si", USES_CFG),
            (b"deps.map", map("p/", &digest).as_bytes()),
        ],
    )?;
    let flags = ["--top", "T()", "--deps", "deps.map"];
    for command in ["elab", "names", "observe", "cost"] {
        let mut args = vec![command, "root.si"];
        args.extend(flags);
        let out = same(&dir, &args, 0)?;
        if command == "observe" {
            assert!(
                out.starts_with("(record (file \"p/cfg.si\") 14 5 "),
                "{out}"
            );
            assert!(out.contains(" cfg::Cfg ()) ((int 8))))\n"), "{out}");
        }
        if command == "names" {
            assert!(out.contains(" Wide ((record (struct (package "), "{out}");
            assert!(out.contains(" \"p/cfg.si\" 11 5)\n"), "{out}");
        }
    }
    Ok(())
}

/// A struct of a member of a root directory serializes with the stem and the token `root`. A
/// message prints the name that its reader writes (section 5.6, F83): in the member, its own
/// items are bare, and the items of another member have their stem.
#[test]
fn a_root_member_names_its_items_as_its_reader_writes_them() -> Test {
    let structs = b"struct S {\n    a: UInt[1],\n}\nstruct R {\n    a: UInt[1],\n}\n";
    let err = [
        &structs[..],
        b"module M() domains() {\n    let x: S = R(0);\n}\n",
    ]
    .concat();
    let other = b"module M() domains() {\n    let x: err::S = err::R(0);\n}\n";
    let dir = tree(
        "stem",
        &[
            (b"top/cfg.si", CFG),
            (b"err/err.si", &err),
            (b"two/err.si", structs),
            (b"two/use.si", other),
        ],
    )?;
    let value = same(&dir, &["eval", "top/", "cfg::Cfg(8)"], 0)?;
    assert_eq!(value, "(record (struct root cfg::Cfg ()) ((int 8)))\n");
    let own = same(&dir, &["elab", "err/", "--top", "M()"], 1)?;
    assert!(
        own.starts_with("error[S") && own.contains(" err.si:8:"),
        "{own}"
    );
    assert!(own.ends_with(": expected S, but the value is R\n"), "{own}");
    let used = same(&dir, &["elab", "two/", "--top", "M()"], 1)?;
    assert!(used.contains(" use.si:2:"), "{used}");
    assert!(used.contains("err::S") && used.contains("err::R"), "{used}");
    Ok(())
}

/// Two items of one name in two members of a dependency print their members in one message, and
/// one item of the dependency prints without its member (section 5.6, F83).
#[test]
fn a_message_adds_the_member_only_where_two_items_print_one_text() -> Test {
    let alu = b"pub struct Op {\n    a: UInt[1],\n}\n";
    let csr = b"struct Op {\n    b: UInt[2],\n}\npub fn mk() -> Op {\n    return Op(1);\n}\n";
    let root = b"import r as r;\nmodule T() domains() {\n    let x: r::Op = r::mk();\n}\n";
    let dir = package_r("message-twice", &[("alu.si", alu), ("csr.si", csr)], root)?;
    let out = same(
        &dir,
        &["elab", "root.si", "--top", "T()", "--deps", "deps.map"],
        1,
    )?;
    assert!(
        out.contains("r::alu::Op") && out.contains("r::csr::Op"),
        "{out}"
    );
    let one = b"import r as r;\nmodule T() domains() {\n    let x: r::Op = 1;\n}\n";
    let dir = package_r("message-once", &[("alu.si", alu), ("csr.si", csr)], one)?;
    let out = same(
        &dir,
        &["elab", "root.si", "--top", "T()", "--deps", "deps.map"],
        1,
    )?;
    assert!(
        out.ends_with(": expected r::Op, but the value is Int\n"),
        "{out}"
    );
    Ok(())
}

/// The text of a line has no control character.
fn plain_line(out: &str) -> bool {
    !out.bytes().any(|b| b < 0x20 && b != b'\n')
}

/// The bound of a message cuts a name of a member inside its stem (section 5.6, F83). The
/// message drops the part of the stem before the cut and keeps the rest of its text, in the root
/// and for a member of a dependency.
#[test]
fn a_cut_stem_keeps_the_rest_of_the_message() -> Test {
    let field = "    a: UInt[1],\n";
    let structs = (0..7)
        .map(|k| format!("struct L{k} {{\n{field}}}\n"))
        .collect::<Vec<_>>()
        .concat();
    let mut elements = vec!["L0(0)".to_owned()];
    elements.extend((1..120).map(|i| format!("ssssssss::L{}(0)", i % 7)));
    let a = format!(
        "struct L0 {{\n{field}}}\nmodule M() domains() {{\n    let t = ({});\n    \
         let y = t.zz;\n}}\n",
        elements.join(", ")
    );
    let dir = tree(
        "cut-stem",
        &[
            e(b"r/a.si", a.as_bytes()),
            e(b"r/ssssssss.si", structs.as_bytes()),
        ],
    )?;
    let out = same(&dir, &["elab", "r/", "--top", "M()"], 1)?;
    assert!(out.contains("(L0, ssssssss::L1, ssssssss::L2, "), "{out}");
    assert!(out.ends_with("... has no field `zz`\n"), "{out}");
    assert!(plain_line(&out), "{out}");
    let s = format!("pub struct S {{\n{field}}}\n");
    let q = format!("pub struct Q {{\n{field}}}\n");
    let pairs = vec!["r::S(0), r::Q(0)"; 60].join(", ");
    let root = format!(
        "import r as r;\nstruct P {{\n{field}}}\nmodule T() domains() {{\n    \
         let t = (P(0), {pairs});\n    let y = t.zz;\n}}\n"
    );
    let members = [("aaa.si", s.as_bytes()), ("ssssssss.si", q.as_bytes())];
    let dir = package_r("cut-stem-dep", &members, root.as_bytes())?;
    let args = ["elab", "root.si", "--top", "T()", "--deps", "deps.map"];
    let out = same(&dir, &args, 1)?;
    assert!(out.contains("(P, r::S, r::Q, r::S, "), "{out}");
    assert!(out.ends_with("... has no field `zz`\n"), "{out}");
    assert!(plain_line(&out), "{out}");
    Ok(())
}

/// In its own member, an item with a prelude type name keeps its stem, so it never prints as the
/// prelude type (section 5.6, F83). An item of a dependency keeps its prefix.
#[test]
fn a_prelude_name_of_the_own_member_keeps_its_stem() -> Test {
    let key = b"struct PortKey {\n    name: String,\n}\nmodule M() {\n    \
        input a: Bool as PortKey(\"x\");\n}\n";
    let tag = b"enum PortKey: UInt[1] { A = 0, B = 1 }\nmodule M() {\n    \
        input x: PortKey;\n    output y: Bool;\n    y := x;\n}\n";
    let cond = b"struct Bool {\n    a: UInt[1],\n}\nfn f() -> Int {\n    \
        return if (Bool(1)) { 1 } else { 0 };\n}\nmodule M() domains() {\n    let x = f();\n}\n";
    let dir = tree(
        "prelude-stem",
        &[
            e(b"key/a.si", key),
            e(b"tag/a.si", tag),
            e(b"cond/a.si", cond),
        ],
    )?;
    let out = same(&dir, &["elab", "key/", "--top", "M()"], 1)?;
    assert!(
        out.contains("or `PortKey`, not a value of `a::PortKey`;"),
        "{out}"
    );
    let out = same(&dir, &["elab", "tag/", "--top", "M()"], 1)?;
    assert!(
        out.ends_with(": expected Bool, but the value is hardware a::PortKey\n"),
        "{out}"
    );
    let out = same(&dir, &["elab", "cond/", "--top", "M()"], 1)?;
    assert!(
        out.ends_with(": a condition is a Bool, not a::Bool\n"),
        "{out}"
    );
    let dep = b"pub struct PortKey {\n    name: String,\n}\n";
    let root = b"import r as r;\nmodule T() {\n    \
        input a: Bool as r::PortKey(\"x\");\n}\n";
    let dir = package_r("prelude-stem-dep", &[("a.si", dep)], root)?;
    let args = ["elab", "root.si", "--top", "T()", "--deps", "deps.map"];
    let out = same(&dir, &args, 1)?;
    assert!(
        out.contains("or `PortKey`, not a value of `r::PortKey`;"),
        "{out}"
    );
    Ok(())
}

/// `certify` of a root directory writes the digest of the listing of the directory in the
/// `root` line of the certificate (contracts spec, section 9, F83).
#[test]
fn a_certificate_of_a_root_directory_has_the_digest_of_its_listing() -> Test {
    let source = include_bytes!("../../../tests/source/certify/counter.si");
    let map =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source/certify/counter.deps");
    let dir = tree("certify", &[(b"top/counter.si", source)])?;
    let [(_, mut rust), _] = front_ends();
    let out = spawn(
        rust.current_dir(&dir)
            .arg("certify")
            .arg("top/")
            .args(["--top", "Counter(4)", "--deps"])
            .arg(&map)
            .arg("out/c"),
        "",
    )?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cert = std::fs::read_to_string(dir.join("out/c.cert"))?;
    let line = format!(
        "(digest file root {})",
        listing_digest("counter.si", source)
    );
    assert!(cert.contains(&line), "{cert}");
    Ok(())
}

/// The digest of a directory with the members `members`, each a name and its bytes, in member
/// order.
fn listing_of(members: &[(&str, &[u8])]) -> String {
    package::sha256::hex(&package::sha256::hash(&package::listing(members)))
}

/// The member `alu` of the package `r` (slice 4b of #840): an enum, a generic struct, a type
/// alias, a constant, a function, a `comptime fn`, and a module. Each kind is used across the
/// members, in both directions, and the two `comptime fn` call each other in a cycle.
const ALU: &[u8] = b"pub enum Op: UInt[1] { Add = 0, Sub = 1 }
pub struct Pair(comptime W: Nat) {
    a: UInt[W],
    b: UInt[W],
}
type Word = UInt[4];
const ONE: UInt[4] = 1;
comptime fn od(n: Nat) -> Bool {
    return if (n == 0) { false } else { csr::ev(n - 1) };
}
fn twice(x: Word) -> Word {
    return csr::bump(x) +% alu::ONE;
}
pub fn apply(o: Op, p: Pair[4]) -> UInt[4] {
    return match (o) { Op::Add => p.a +% p.b, Op::Sub => twice(p.a -% p.b) };
}
module Inner() domains() {
    input a: alu::Word;
    output q: Word;
    q := a.csr::bump();
}
";

/// The member `csr` of the package `r`: a helper, the other half of the cycle, and the `pub`
/// module that the root instantiates. It names the items of `alu` through `alu::`.
const CSR: &[u8] = b"fn bump(x: UInt[4]) -> UInt[4] {
    return x +% 1;
}
comptime fn ev(n: Nat) -> Bool {
    return if (n == 0) { true } else { alu::od(n - 1) };
}
pub module Core(comptime p: alu::Pair[4]) domains() {
    input o: alu::Op;
    output q: UInt[4];
    instance i = alu::Inner();
    i.a := alu::apply(o, p);
    q := if (alu::od(3)) { i.q } else { csr::bump(i.q) };
}
";

/// A root that uses the `pub` items of both members of `r` flat, as `r::x`.
const USES_R: &[u8] = b"import r as r;
module T() domains() {
    input o: r::Op;
    output y: UInt[4];
    instance c = r::Core(r::Pair[4](1, 2));
    c.o := o;
    diagnostic(\"pair\", r::Pair[4](3, 4));
    y := c.q;
}
";

/// A tree with the package `r` in the folder `r/`, its members created in the order of
/// `members`, the root `root.si`, and its map.
fn package_r(name: &str, members: &[(&str, &[u8])], root: &[u8]) -> std::io::Result<PathBuf> {
    let mut sorted = members.to_vec();
    sorted.sort_by_key(|(n, _)| *n);
    let deps = format!(
        "(deps\n  (root (aliases (r 0)))\n  (package 0 \"r\" \"1.0.0\" \"path+r\" {} \"r/\" \
         (aliases)))\n",
        listing_of(&sorted)
    );
    let paths: Vec<String> = members.iter().map(|(n, _)| format!("r/{n}")).collect();
    let mut files: Files = paths
        .iter()
        .zip(members)
        .map(|(p, (_, b))| e(p.as_bytes(), b))
        .collect();
    files.push(e(b"root.si", root));
    files.push(e(b"deps.map", deps.as_bytes()));
    tree(name, &files)
}

/// The outputs of `elab`, `names`, `observe`, `schema`, and `cost` of `root.si` in the folder
/// `dir`, which agree in both front ends.
fn outputs(dir: &Path, top: &str) -> Result<Vec<String>, String> {
    ["elab", "names", "observe", "schema", "cost"]
        .iter()
        .map(|c| same(dir, &[c, "root.si", "--top", top, "--deps", "deps.map"], 0))
        .collect()
}

/// A package directory with two members elaborates the same in both front ends. The root uses a
/// `pub` item of each member flat, and each member names the items of the other through its
/// stem: a struct, a generic struct, an enum and its variants, a type alias, a constant, a
/// function, a receiver call `x.csr::f()`, a module, and a cycle of `comptime fn`. The output
/// does not depend on the order in which the members came into being.
#[test]
fn a_package_directory_with_two_members_agrees() -> Test {
    let one = package_r("members-ab", &[("alu.si", ALU), ("csr.si", CSR)], USES_R)?;
    let two = package_r("members-ba", &[("csr.si", CSR), ("alu.si", ALU)], USES_R)?;
    let out = outputs(&one, "T()")?;
    assert_eq!(out, outputs(&two, "T()")?);
    assert!(out[1].contains(" \"r/csr.si\" "), "{}", out[1]);
    assert!(out[1].contains(" \"r/alu.si\" "), "{}", out[1]);
    assert!(out[2].starts_with("(record 7 5 "), "{}", out[2]);
    Ok(())
}

/// A member of a dependency that is no `pub` item is "Private item" for the root, and the first
/// error of a package is the same in both front ends, with the path of its member, whatever the
/// order of the faults: an `S002` in a later member wins over an `S003` in an earlier one.
#[test]
fn the_first_error_of_a_package_directory_names_its_member() -> Test {
    let private = b"import r as r;\nmodule T() domains() {\n    instance i = r::Inner();\n}\n";
    let dir = package_r(
        "members-private",
        &[("alu.si", ALU), ("csr.si", CSR)],
        private,
    )?;
    let out = same(
        &dir,
        &["elab", "root.si", "--top", "T()", "--deps", "deps.map"],
        1,
    )?;
    assert!(
        out.starts_with("error[S003]: 3:21: `Inner` is private"),
        "{out}"
    );
    let unknown = b"fn f() -> Bool { return alu::k(); }\n";
    let twice = b"pub module Core() domains() {\n}\n";
    for (case, members, start) in [
        (
            "s003-s003",
            vec![
                ("a.si", &unknown[..]),
                ("alu.si", ALU),
                ("csr.si", CSR),
                ("z.si", unknown),
            ],
            "error[S003]: r/a.si:1:30: the file `r/alu.si` has no item `k`",
        ),
        (
            "s003-s002",
            vec![
                ("a.si", &unknown[..]),
                ("alu.si", ALU),
                ("csr.si", CSR),
                ("z.si", twice),
            ],
            "error[S002]: r/z.si:1:12: the module `Core` is declared here and in `r/csr.si` at 7:12",
        ),
    ] {
        let dir = package_r(&format!("members-{case}"), &members, USES_R)?;
        let out = same(
            &dir,
            &["elab", "root.si", "--top", "T()", "--deps", "deps.map"],
            1,
        )?;
        assert!(out.starts_with(start), "{case}: {out}");
    }
    Ok(())
}

/// A root directory of two, three, and ten members elaborates the same in both front ends. The
/// top can be a module of any member. A chain of calls runs through each member by its stem.
#[test]
fn a_root_directory_with_several_members_agrees() -> Test {
    for n in [2, 3, 10] {
        let texts: Vec<String> = (0..n)
            .map(|i| {
                let call = if i + 1 < n {
                    format!("m{}::f{}(x) +% 1", i + 1, i + 1)
                } else {
                    "x".to_owned()
                };
                let mut t = format!("fn f{i}(x: UInt[4]) -> UInt[4] {{\n    return {call};\n}}\n");
                if i == n / 2 {
                    t.push_str(
                        "module Top() domains() {\n    input a: UInt[4];\n    output q: UInt[4];\n    \
                         q := m0::f0(a);\n}\n",
                    );
                }
                t
            })
            .collect();
        let names: Vec<String> = (0..n).map(|i| format!("top/m{i}.si")).collect();
        let files: Files = names
            .iter()
            .zip(&texts)
            .map(|(p, t)| e(p.as_bytes(), t.as_bytes()))
            .collect();
        let dir = tree(&format!("root-{n}"), &files)?;
        for c in ["elab", "names", "observe", "cost"] {
            same(&dir, &[c, "top/", "--top", "Top()"], 0)?;
        }
    }
    Ok(())
}

/// `parse` of a root directory with several members dumps each member after a line with its
/// name, and a root directory with one member dumps as its file (F83).
#[test]
fn parse_of_a_root_directory_dumps_each_member() -> Test {
    let dir = tree(
        "parse-members",
        &[
            (b"two/a.si", b"const A: Nat = 1;\n"),
            (b"two/b.si", b"const B: Nat = 2;\n"),
            (b"one/a.si", b"const A: Nat = 1;\n"),
        ],
    )?;
    let a = same(&dir, &["parse", "one/a.si"], 0)?;
    assert_eq!(same(&dir, &["parse", "one/"], 0)?, a);
    let two = same(&dir, &["parse", "two/"], 0)?;
    assert!(
        two.starts_with(&format!("(file \"a.si\")\n{a}(file \"b.si\")\n")),
        "{two}"
    );
    Ok(())
}

/// `eval` on a root directory names an item of a member only as `stem::x`: a bare name is not
/// declared, and an import alias of a member names nothing, so `eval` reaches no item of a
/// dependency (F83).
#[test]
fn eval_on_a_root_directory_names_items_through_their_stems() -> Test {
    let digest = listing_digest("cfg.si", CFG);
    let top = b"import p as a;\npub const K: Nat = 3;\n";
    let dir = tree(
        "eval-stems",
        &[
            (b"top/cfg.si", CFG),
            (b"top/use.si", top),
            (b"p/cfg.si", CFG),
            (b"deps.map", map("p/", &digest).as_bytes()),
        ],
    )?;
    let deps = ["--deps", "deps.map"];
    assert_eq!(
        same(&dir, &["eval", "top/", "use::K", deps[0], deps[1]], 0)?,
        "(int 3)\n"
    );
    let bare = same(&dir, &["eval", "top/", "K", deps[0], deps[1]], 1)?;
    assert!(
        bare.starts_with("error[S003]: 1:1: `K` is not declared"),
        "{bare}"
    );
    let alias = same(&dir, &["eval", "top/", "a::Cfg(8)", deps[0], deps[1]], 1)?;
    assert!(
        alias.starts_with(
            "error[S003]: 1:1: `a` is not an enum, an import, or a file of this package"
        ),
        "{alias}"
    );
    Ok(())
}

/// The rule "Head of a path" (F83): a local with the name of an import alias does not hide the
/// alias in a path, also after the dot of a receiver call. The source suites cannot hold these
/// cases without an error, because a design with a package counts in the cap of `tests_tags`
/// (#720).
#[test]
fn a_local_does_not_hide_an_import_alias_in_a_path() -> Test {
    let lib = b"pub const K: UInt[4] = 5;\npub fn id(x: UInt[4]) -> UInt[4] {\n    return x;\n}\n";
    let root = b"import p as a;\nmodule M() domains() {\n    input x: UInt[4];\n    \
        output y: UInt[4];\n    output z: UInt[4];\n    let a = 1;\n    y := a::K;\n    \
        z := x.a::id();\n}\n";
    let digest = package::sha256::hex(&package::sha256::hash(lib));
    let dir = tree(
        "head-alias",
        &[
            (b"p.si", lib),
            (b"root.si", root),
            (b"deps.map", map("p.si", &digest).as_bytes()),
        ],
    )?;
    for c in ["elab", "names", "observe", "cost"] {
        same(
            &dir,
            &[c, "root.si", "--top", "M()", "--deps", "deps.map"],
            0,
        )?;
    }
    Ok(())
}

/// A receiver call `x.f()` with a bare name finds a function of the own member or of the
/// prelude, never one of another member (section 5.6, F83): the name is not declared.
#[test]
fn a_bare_receiver_call_does_not_reach_another_member() -> Test {
    let f = b"fn f(x: UInt[4]) -> UInt[4] {\n    return x;\n}\n";
    let m = b"module M() domains() {\n    input x: UInt[4];\n    output y: UInt[4];\n    \
        y := x.f();\n}\n";
    let dir = tree("receiver-member", &[(b"top/a.si", f), (b"top/b.si", m)])?;
    let out = same(&dir, &["elab", "top/", "--top", "M()"], 1)?;
    assert!(
        out.starts_with("error[S003]: b.si:4:12: `f` is not declared"),
        "{out}"
    );
    Ok(())
}

/// `S019` still rejects a constant, a type, and a module that depend on themselves across the
/// members of a directory (section 5.6, F83).
#[test]
fn a_cycle_across_members_is_s019() -> Test {
    let module = "the instantiation of `M` depends on itself, with the same arguments; change an \
                  argument at each level, and end the recursion with a `comptime if`";
    let cases: [(&str, &[u8], &[u8], String); 3] = [
        (
            "const",
            b"const A: Nat = b::B;\n",
            b"const B: Nat = a::A;\nmodule M() domains() {\n    let z = B;\n}\n",
            "a.si:1:16: `b::B` depends on itself".to_owned(),
        ),
        (
            "type",
            b"type T = b::U;\n",
            b"type U = a::T;\nmodule M() domains() {\n    let z = U;\n}\n",
            "a.si:1:10: `b::U` depends on itself".to_owned(),
        ),
        (
            "module",
            b"module N() domains() {\n    instance m = b::M();\n}\n",
            b"module M() domains() {\n    instance n = a::N();\n}\n",
            format!("a.si:2:5: {module}"),
        ),
    ];
    for (case, a, b, line) in cases {
        let dir = tree(
            &format!("cycle-{case}"),
            &[(b"top/a.si", a), (b"top/b.si", b)],
        )?;
        let out = same(&dir, &["elab", "top/", "--top", "M()"], 1)?;
        assert_eq!(out, format!("error[S019]: {line}\n"), "{case}");
    }
    Ok(())
}

/// In a root directory, `pub` has no effect, so two members can each have a `pub` item of one
/// name, and two private constants of one name in two members are valid in any directory
/// (section 5.6, F83).
#[test]
fn pub_names_need_not_be_unique_in_a_root_directory() -> Test {
    let a = b"pub fn g(x: UInt[4]) -> UInt[4] {\n    return x;\n}\nconst TENS: Nat = 6;\n";
    let b = b"pub fn g(x: UInt[4]) -> UInt[4] {\n    return x +% 1;\n}\nconst TENS: Nat = 6;\n\
        module M() domains() {\n    input x: UInt[4];\n    output y: UInt[4];\n    \
        y := a::g(b::g(x));\n}\n";
    let dir = tree("root-pub", &[(b"top/a.si", a), (b"top/b.si", b)])?;
    for c in ["elab", "names", "observe", "cost"] {
        same(&dir, &[c, "top/", "--top", "M()"], 0)?;
    }
    Ok(())
}

/// `build` of a root directory with more than one member validates and writes its artifacts
/// next to the directory (section 8.1, F83).
#[test]
fn build_of_a_root_directory_with_more_members_validates() -> Test {
    let leaf =
        b"pub module Leaf() domains() {\n    input a: UInt[4];\n    output q: UInt[4];\n    \
        q := a;\n}\n";
    let top = b"module Top() domains() {\n    input a: UInt[4];\n    output q: UInt[4];\n    \
        instance l = leaf::Leaf();\n    l.a := a;\n    q := l.q;\n}\n";
    let dir = tree(
        "build-members",
        &[(b"top/leaf.si", leaf), (b"top/top.si", top)],
    )?;
    let [(_, mut rust), _] = front_ends();
    let out = spawn(
        rust.current_dir(&dir)
            .args(["build", "top/", "--top", "Top()"]),
        "",
    )?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0)),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(dir.join("top.sil").is_file() && dir.join("top.names").is_file());
    Ok(())
}

/// A top selection that names no module of the root is a usage error with exit code 2. Its text
/// names a root directory as such, with and without the last `/`, and a one-file root keeps the
/// text of a file (section 8, #913). Both front ends print the same text, `silicon` after its
/// prefix.
#[test]
fn a_top_that_is_no_module_names_a_root_directory() -> Test {
    let dir = tree("no-top", &[(b"top/cfg.si", CFG), (b"one.si", CFG)])?;
    for (root, text) in [
        ("top/", "`Nope` is not a module of the root directory"),
        ("top", "`Nope` is not a module of the root directory"),
        ("one.si", "`Nope` is not a module of the file"),
    ] {
        let args = ["elab", root, "--top", "Nope()"];
        usage(&dir, &args, text)?;
        for (name, out) in run_both(&dir, &args)? {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let line = stderr.strip_prefix("silicon: ").unwrap_or(&stderr);
            assert_eq!(line, format!("{text}\n"), "{name} {root}");
        }
    }
    Ok(())
}

/// A position of the command line, the expression of `eval` and the top selection, has no file,
/// so its error line has no path: for a file root and for a root directory, never a member
/// (section 8, F83).
#[test]
fn an_error_of_the_command_line_names_no_file() -> Test {
    let dir = tree(
        "command-line",
        &[
            (b"top/cfg.si", CFG),
            (b"top/use.si", b"pub const K: Nat = 3;\n"),
            (b"one.si", CFG),
        ],
    )?;
    for root in ["top/", "one.si"] {
        let bare = same(&dir, &["eval", root, "missing"], 1)?;
        assert_eq!(
            bare, "error[S003]: 1:1: `missing` is not declared\n",
            "{root}"
        );
        let fuel = same(&dir, &["eval", root, "1", "--fuel", "0"], 1)?;
        assert!(fuel.starts_with("error[S015]: 1:1: "), "{root}: {fuel}");
        let top = same(&dir, &["elab", root, "--top", "Leaf()"], 1)?;
        assert!(top.starts_with("error[S007]: 1:1: "), "{root}: {top}");
    }
    Ok(())
}
