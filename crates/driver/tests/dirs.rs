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

/// Both front ends exit 2 with no output on `args`.
fn usage(dir: &Path, args: &[&str]) -> Test {
    for (name, out) in run_both(dir, args)? {
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name} {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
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
#[test]
fn a_broken_rule_of_the_discovery_is_a_usage_error() -> Test {
    let long = format!("d/{}.si", "a".repeat(65));
    let cases: Vec<(&str, Files)> = vec![
        ("upper", vec![e(b"d/Alu.si", COUNTER)]),
        ("upper-ext", vec![e(b"d/alu.SI", COUNTER)]),
        ("dash", vec![e(b"d/csr-file.si", COUNTER)]),
        ("lib", vec![e(b"d/lib.si", COUNTER)]),
        ("keyword", vec![e(b"d/fn.si", COUNTER)]),
        ("std", vec![e(b"d/std.si", COUNTER)]),
        ("long", vec![e(long.as_bytes(), COUNTER)]),
        (
            "sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/sub/x.si", COUNTER)],
        ),
        (
            "deep",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/deep/x.SI", COUNTER)],
        ),
        (
            "link-file",
            vec![e(b"d/m.si", COUNTER), e(b"d/a.si", b"->m.si")],
        ),
        ("link-dir", vec![e(b"d/m.si", COUNTER), e(b"d/x", b"->..")]),
        (
            "link-sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/up", b"->..")],
        ),
        ("empty", vec![e(b"d/", b"")]),
        ("readme", vec![e(b"d/README.md", b"x")]),
        ("utf8-member", vec![e(b"d/a\xff.si", COUNTER)]),
        (
            "utf8-other",
            vec![e(b"d/m.si", COUNTER), e(b"d/n\xff.txt", b"x")],
        ),
        (
            "utf8-sub",
            vec![e(b"d/m.si", COUNTER), e(b"d/docs/n\xff.md", b"x")],
        ),
        ("two", vec![e(b"d/a.si", COUNTER), e(b"d/b.si", COUNTER)]),
        (
            "dir-member",
            vec![e(b"d/m.si", COUNTER), e(b"d/x.si/", b"")],
        ),
        ("content", vec![e(b"d/m.si", b"\xff\xfe")]),
        ("missing", vec![e(b"e/m.si", COUNTER)]),
    ];
    let root = b"import p as q;\nmodule T() domains() {\n}\n";
    let deps = map("d/", &"0".repeat(64));
    for (name, files) in cases {
        let mut files = files;
        files.push(e(b"root.si", root));
        files.push(e(b"deps.map", deps.as_bytes()));
        let dir = tree(&format!("rule-{name}"), &files)?;
        usage(&dir, &["parse", "d/"])?;
        usage(&dir, &["elab", "d/", "--top", "Counter(4)"])?;
        usage(&dir, &["parse", "root.si", "--deps", "deps.map"])?;
    }
    let dir = tree("rule-file", &[(b"m.si", COUNTER)])?;
    usage(&dir, &["parse", "m.si/"])?;
    usage(&dir, &["parse", "none/"])?;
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
