// SPDX-License-Identifier: Apache-2.0
//! The scaling test of pass 0 (issue #535, front-end spec 5.5 and criterion 9 of 12.6). Pass 0
//! charges no fuel, and its bound is linear in the bytes of the map and of the files. Each map
//! runs at five growing sizes with the test counters. The work `W` is the sum of all counters of
//! steps 2 to 5 (the syntax, the entries, the alias tables, and the cycle walk) and of the build
//! of the workspace. Steps 1 and 6 (the usage errors of the files) and step 7 (the SHA-256 of
//! the bytes of each file) are outside the test: the driver reads the files, and the digest is
//! one pass over the bytes. Two checks hold. The work stays within `C * s`, with `s`
//! the length of the map in bytes. The work for each byte at the largest size is at most twice
//! the work for each byte at the smallest size, so a growth faster than the bytes fails. The
//! checks count work and never time, so the result is exact and the same on each machine.
//!
//! The maps are the `DEPS` maps of the templates of `tests/source/scaling/` that grow with the
//! size, at the sizes of their `SCALE` line, and the generated shapes of `generated`. A fixed
//! map gives a constant series, which checks nothing, so the test skips it.

use crate::counters::{last, reset};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// The constant of the absolute check: the next power of 2 of 4 times the largest `W / s` of
/// the maps. The largest is 2.5, of the long strings.
const C: u64 = 16;

/// The work of the checks of steps 2 to 5 and of the build of the workspace of the map `text`.
fn work(text: &str) -> Result<u64, String> {
    reset();
    let map = crate::check(text)
        .map_err(|e| format!("{} {}:{} {}", e.code, e.pos.line, e.pos.col, e.message))?;
    let files = (0..map.paths().count())
        .map(|_| vec![crate::Member::file(())])
        .collect();
    let _ = map.workspace(vec![crate::Member::file(())], files);
    Ok(last().total())
}

/// One run: the size, the work, and the bytes of the map.
#[derive(Clone, Copy, Debug)]
struct Point {
    n: u64,
    w: u64,
    s: u64,
}

/// The verdict on a series of runs: the absolute check, then the growth of the work for each
/// byte from the first to the last run.
fn judge(points: &[Point], c: u64) -> Result<(), String> {
    for p in points {
        if p.w > c * p.s {
            return Err(format!(
                "N={}: the work {} is above {c} * {}",
                p.n, p.w, p.s
            ));
        }
    }
    if let (Some(a), Some(b)) = (points.first(), points.last())
        && u128::from(b.w) * u128::from(a.s) > 2 * u128::from(a.w) * u128::from(b.s)
    {
        return Err(format!(
            "the work for each byte grows from {}/{} to {}/{}",
            a.w, a.s, b.w, b.s
        ));
    }
    Ok(())
}

fn table(points: &[Point]) -> String {
    let mut out = String::from("      N        W        s\n");
    for p in points {
        let _ = writeln!(out, "{:>7} {:>8} {:>8}", p.n, p.w, p.s);
    }
    out
}

/// The text of the map template `text` at the size `n`. A map uses a subset of the rules of the
/// templates (`tests_scaling.rs` of the crate `elab`): `{N}` is the size, and a block between
/// `// REPEAT i COUNT` and `// END` repeats COUNT times with `{i}` as the number of the copy. A
/// map has no braces of its own, so a brace in the result is a rule outside the subset.
fn expand(text: &str, n: u64) -> Result<String, String> {
    let size = |l: &str| l.replace("{N}", &n.to_string());
    let mut out = String::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some(rest) = line.strip_prefix("// REPEAT ") else {
            out.push_str(&size(line));
            out.push('\n');
            continue;
        };
        let (var, count) = rest.split_once(' ').ok_or("a bad `// REPEAT` line")?;
        let count: u64 = size(count)
            .trim()
            .parse()
            .map_err(|e| format!("count {count}: {e}"))?;
        let block: Vec<&str> = lines
            .by_ref()
            .take_while(|l| !l.starts_with("// END"))
            .collect();
        for i in 0..count {
            for l in &block {
                out.push_str(&size(l).replace(&format!("{{{var}}}"), &i.to_string()));
                out.push('\n');
            }
        }
    }
    if out.contains(['{', '}']) {
        return Err("a rule outside the subset of a map".to_owned());
    }
    Ok(out)
}

/// The value after the header line `// <key> ` of the template `text`.
fn header<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines()
        .find_map(|l| l.strip_prefix("// ")?.strip_prefix(key)?.strip_prefix(' '))
}

/// The `DEPS` maps of the templates of `tests/source/scaling/`: the name of the template, its
/// sizes, and the text of its map template.
fn template_maps() -> Vec<(String, Vec<u64>, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source/scaling");
    let read =
        |p: &Path| std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "si"))
        .collect();
    files.sort();
    files
        .into_iter()
        .filter_map(|p| {
            let text = read(&p);
            let deps = header(&text, "DEPS")?.trim().to_owned();
            let scale =
                header(&text, "SCALE").unwrap_or_else(|| panic!("{}: no SCALE", p.display()));
            let mut words = scale.split_whitespace();
            let name = words.next().unwrap_or_default().to_owned();
            let sizes = words
                .map(|w| {
                    w.parse()
                        .unwrap_or_else(|e| panic!("{name}: size {w}: {e}"))
                })
                .collect();
            Some((name, sizes, read(&dir.join(deps))))
        })
        .collect()
}

/// A map of `n` packages without a cycle. The root table is `root`. The package `i` has the
/// source `path+` and the path `p{i}/` with `long` more bytes each, and an alias `a{d}` of the
/// package `i + d` for each `d` of `steps` below `n - i`.
fn packages(n: u64, root: &str, long: usize, steps: &[u64]) -> String {
    let digest = "a".repeat(64);
    let pad = "x".repeat(long);
    let mut text = format!("(deps (root (aliases {root}))");
    for i in 0..n {
        let mut aliases = String::new();
        for d in steps.iter().filter(|d| i + **d < n) {
            let _ = write!(aliases, " (a{d} {})", i + d);
        }
        let _ = write!(
            text,
            "\n(package {i} \"p{i}\" \"1.0.0\" \"path+{pad}\" {digest} \"p{i}/{pad}lib.si\" (aliases{aliases}))"
        );
    }
    text.push(')');
    text
}

/// The shapes of the alias graph that the templates do not make, each as a map of the size `n`.
/// A chain has one alias in each table. A wide root has `n` aliases in one table. A ladder
/// gives each package an alias of the next three, so each package has up to three incoming
/// edges: a walk that enters a visited package again is exponential on it. A long map has a
/// source and a path of `16 n` bytes in each of its 16 entries.
fn generated(n: u64) -> [(&'static str, String); 4] {
    let wide = (0..n).fold(String::new(), |mut s, i| {
        let _ = write!(s, " (r{i} {i})");
        s
    });
    let width = usize::try_from(16 * n).unwrap_or(usize::MAX);
    [
        ("chain", packages(n, "(p 0)", 0, &[1])),
        ("wide root", packages(n, &wide, 0, &[])),
        ("ladder", packages(n, "(p 0)", 0, &[1, 2, 3])),
        ("long strings", packages(16, "(p 0)", width, &[1])),
    ]
}

fn series(name: &str, sizes: &[u64], map: impl Fn(u64) -> Result<String, String>) -> Vec<Point> {
    sizes
        .iter()
        .map(|&n| {
            let text = map(n).unwrap_or_else(|e| panic!("{name}: N={n}: {e}"));
            let w = work(&text).unwrap_or_else(|e| panic!("{name}: N={n} is rejected: {e}"));
            Point {
                n,
                w,
                s: text.len() as u64,
            }
        })
        .collect()
}

/// Each map stays within `C` times its bytes, and its work for each byte does not grow. A map
/// that pass 0 rejects fails: a template map is a map that pass 0 accepts.
#[test]
fn pass_0_stays_linear_in_the_bytes_of_the_map() {
    let maps = template_maps();
    let mut all: Vec<(String, Vec<Point>)> = maps
        .iter()
        .map(|(name, sizes, text)| (name.clone(), series(name, sizes, |n| expand(text, n))))
        .filter(|(_, points)| points.first().map(|p| p.s) != points.last().map(|p| p.s))
        .collect();
    assert!(
        all.iter().any(|(name, _)| name == "extern_entries"),
        "no growing map of the template extern_entries"
    );
    let sizes = [16, 32, 64, 128, 256];
    for (k, (name, _)) in generated(1).iter().enumerate() {
        let points = series(name, &sizes, |n| Ok(generated(n)[k].1.clone()));
        all.push(((*name).to_owned(), points));
    }
    for (name, points) in &all {
        if let Err(why) = judge(points, C) {
            panic!("scaling {name}: {why}\n{}", table(points));
        }
    }
}

#[test]
fn a_map_template_expands_its_repeats_and_rejects_other_rules() {
    let text = "(x {N}\n// REPEAT i {N}\n(e{i})\n// END\n)";
    assert_eq!(expand(text, 2).unwrap(), "(x 2\n(e0)\n(e1)\n)\n");
    assert!(expand("NEST{a|b|c}", 2).is_err());
    assert!(expand("{N2}", 2).is_err());
}

fn points(w: impl Fn(u64) -> u64) -> Vec<Point> {
    (0..5)
        .map(|k| {
            let s = 100u64 << k;
            Point { n: k, w: w(s), s }
        })
        .collect()
}

/// A series whose work is linear in the bytes passes, also with a fixed part.
#[test]
fn a_linear_series_passes() {
    assert_eq!(judge(&points(|s| 3 * s), 4), Ok(()));
    assert_eq!(judge(&points(|s| 3 * s + 200), 8), Ok(()));
}

/// A series whose work grows with the square of the bytes fails, also below the constant.
#[test]
fn a_quadratic_series_fails() {
    let r = judge(&points(|s| s * s / 100), 1_000_000);
    assert!(r.is_err_and(|e| e.contains("grows")));
}

/// A series above `C` times its bytes fails.
#[test]
fn a_series_above_the_bound_fails() {
    let r = judge(&points(|s| 5 * s), 4);
    assert!(r.is_err_and(|e| e.contains("above")));
}
