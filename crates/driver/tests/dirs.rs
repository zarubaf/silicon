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
    let two = "d/: a package directory has one member in this version (#840); keep one `.si` \
               file, or start the names of the others with `_`";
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
            "two",
            vec![e(b"d/a.si", COUNTER), e(b"d/b.si", COUNTER)],
            two.to_owned(),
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

/// A struct of a member of a root directory serializes with the stem and the token `root`, and
/// a message prints it with the stem, also in the member itself, until slice 4b of #840.
#[test]
fn a_root_member_names_its_items_with_its_stem() -> Test {
    let err = b"struct S {\n    a: UInt[1],\n}\nstruct R {\n    a: UInt[1],\n}\n\
        module M() domains() {\n    let x: S = R(0);\n}\n";
    let dir = tree("stem", &[(b"top/cfg.si", CFG), (b"err/err.si", err)])?;
    let value = same(&dir, &["eval", "top/", "Cfg(8)"], 0)?;
    assert_eq!(value, "(record (struct root cfg::Cfg ()) ((int 8)))\n");
    let error = same(&dir, &["elab", "err/", "--top", "M()"], 1)?;
    assert!(
        error.starts_with("error[S") && error.contains(" err.si:8:"),
        "{error}"
    );
    assert!(
        error.contains("err::S") && error.contains("err::R"),
        "{error}"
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
