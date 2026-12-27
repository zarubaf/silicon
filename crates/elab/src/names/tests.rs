// SPDX-License-Identifier: Apache-2.0
//! The cases of `Silicon.Source.Test.Names` in Lean. The round trip `decode(encode(p)) ==
//! Some(p)` holds on each name of a generated set and on random names. The set has user names
//! equal to each core keyword, names close to the made fields, and each made field form. Each
//! encoded name matches the core name pattern and is not a core keyword.

use super::*;
use crate::types::{Ty, Types};
use proptest::prelude::*;

const KEYWORDS: [&str; 44] = [
    "design",
    "module",
    "extern",
    "input",
    "output",
    "clock",
    "bits",
    "deps",
    "let",
    "reg",
    "next",
    "mem",
    "write",
    "inst",
    "assign",
    "reset",
    "sync",
    "const",
    "not",
    "add",
    "sub",
    "mul",
    "and",
    "or",
    "xor",
    "shl",
    "shru",
    "shrs",
    "concat",
    "icmp",
    "mux",
    "extract",
    "replicate",
    "read",
    "eq",
    "ne",
    "ult",
    "ule",
    "ugt",
    "uge",
    "slt",
    "sle",
    "sgt",
    "sge",
];

/// User names: each core keyword, backend kinds, and names close to the made fields.
fn users() -> Vec<String> {
    let mut out: Vec<String> = KEYWORDS.iter().map(|k| (*k).to_owned()).collect();
    for u in [
        "clk",
        "rst",
        "silicon_reg_r",
        "x",
        "_",
        "_0k",
        "k0",
        "n5",
        "c3",
        "v2",
        "b1",
        "h0",
        "t4",
        "e2",
        "ret",
        "rdata",
        "A_b9",
        "Counter",
    ] {
        out.push(u.to_owned());
    }
    out
}

fn int(digits: &str) -> Int {
    match digits.strip_prefix('-') {
        Some(d) => Int::from_decimal(d).unwrap().neg(),
        None => Int::from_decimal(digits).unwrap(),
    }
}

/// Each made field form, with the boundary values of each number.
fn made() -> Vec<Field> {
    let mut out = vec![
        Field::Int(int("0")),
        Field::Int(int("5")),
        Field::Int(int("-5")),
        Field::Int(int("18446744073709551616")),
        Field::Int(int("-1")),
        Field::Call(0),
        Field::Call(3),
        Field::Version(1),
        Field::Version(12),
        Field::Bool(true),
        Field::Bool(false),
        Field::Digest("3f2a9c0b1d4e5f60".to_owned()),
        Field::Digest("0".to_owned()),
        Field::Temp(0),
        Field::Temp(4),
        Field::Elem(int("0")),
        Field::Elem(int("2")),
        Field::Elem(int("18446744073709551616")),
        Field::Family(0),
        Field::Family(3),
        Field::Family(u32::MAX),
        Field::Release(1, 8, 0),
        Field::Release(0, 0, 0),
        Field::Release(u64::MAX, 10, 2),
    ];
    out.extend(ROLES.iter().map(|r| Field::Role(*r)));
    out
}

fn fields() -> Vec<Field> {
    let mut out = made();
    out.extend(users().into_iter().map(Field::User));
    out
}

fn name(head: &str, rest: Vec<Field>) -> Name {
    Name {
        head: head.to_owned(),
        rest,
    }
}

/// Names of one, two, and three fields.
fn names() -> Vec<Name> {
    let mut out: Vec<Name> = users().iter().map(|u| name(u, vec![])).collect();
    for u in users() {
        for f in fields() {
            out.push(name(&u, vec![f]));
        }
    }
    for u in ["x", "add", "i"] {
        for f in fields() {
            for g in made() {
                out.push(name(u, vec![f.clone(), g]));
            }
        }
    }
    out
}

fn round_trip(p: &Name) -> bool {
    decode(&encode(p)).as_ref() == Some(p)
}

/// The core name pattern `[A-Za-z_][A-Za-z0-9_]*(\$[A-Za-z0-9_]+)*`, and no keyword.
fn legal(p: &Name) -> bool {
    let text = encode(p);
    let mut parts = text.split('$');
    let first = parts.next().unwrap_or("");
    user_field(first)
        && parts.all(|f| !f.is_empty() && f.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        && !core_ir::text::is_keyword(&text)
}

#[test]
fn the_round_trip_on_the_generated_names() {
    let all = names();
    assert!(all.len() > 1000);
    for p in &all {
        assert!(p.valid(), "{p:?}");
        assert!(round_trip(p), "{p:?}");
        assert!(legal(p), "{p:?}");
        assert_eq!(p.byte_size(), encode(p).len() as u64, "{p:?}");
    }
}

#[test]
fn the_keyword_escape() {
    assert_eq!(encode(&name("add", vec![])), "add$0k");
    assert_eq!(encode(&name("add", vec![Field::Version(1)])), "add$1v");
    assert_eq!(encode(&name("addx", vec![])), "addx");
    assert_eq!(
        encode(&name(
            "i",
            vec![Field::Int(int("2")), Field::User("r".into())]
        )),
        "i$2$r"
    );
    assert_eq!(
        encode(&name("f", vec![Field::Call(0), Field::User("t".into())])),
        "f$0c$t"
    );
    assert_eq!(encode(&name("d", vec![Field::Role(Role::Clk)])), "d$0clk");
    assert_eq!(encode(&name("i", vec![Field::Int(int("-5"))])), "i$5n");
    assert_eq!(
        encode(&name(
            "Fifo",
            vec![Field::Int(int("16")), Field::Bool(true)]
        )),
        "Fifo$16$1b"
    );
}

/// The key of a family entry is the made field `<k>f` (section 7.2). It differs from an element
/// `<k>e` and from a loop value `k`, and its text has no leading zeros.
#[test]
fn the_family_field() {
    let entry = |k: u32| name("req", vec![Field::Family(k)]);
    assert_eq!(encode(&entry(3)), "req$3f");
    assert_eq!(
        encode(&name(
            "req",
            vec![Field::Family(3), Field::User("a".into())]
        )),
        "req$3f$a"
    );
    assert_eq!(decode("req$3f"), Some(entry(3)));
    assert_eq!(decode("req$0f"), Some(entry(0)));
    assert_eq!(decode("req$4294967295f"), Some(entry(u32::MAX)));
    assert_eq!(decode("req$4294967296f"), None);
    assert_eq!(decode("req$03f"), None);
    assert_eq!(
        decode("req$f"),
        Some(name("req", vec![Field::User("f".into())]))
    );
    assert_eq!(
        decode("req$3e"),
        Some(name("req", vec![Field::Elem(int("3"))]))
    );
    assert_eq!(entry(10).byte_size(), "req$10f".len() as u64);
}

/// The leaf names of section 7.3. An element `<k>e` differs from the loop value `k`.
#[test]
fn the_leaf_names() {
    let elem = |k: &str| Field::Elem(int(k));
    assert_eq!(encode(&name("r", vec![elem("2")])), "r$2e");
    assert_eq!(
        encode(&name(
            "q",
            vec![Field::Version(1), Field::User("xs".into()), elem("0")]
        )),
        "q$1v$xs$0e"
    );
    assert_eq!(
        encode(&name(
            "f",
            vec![Field::Call(0), Field::Role(Role::Ret), elem("0")]
        )),
        "f$0c$0ret$0e"
    );
    assert_eq!(decode("r$2e"), Some(name("r", vec![elem("2")])));
    assert_eq!(
        decode("p$0e$x"),
        Some(name("p", vec![elem("0"), Field::User("x".into())]))
    );
    assert_eq!(
        decode("p$0$x"),
        Some(name(
            "p",
            vec![Field::Int(int("0")), Field::User("x".into())]
        ))
    );
    for text in ["x$02e", "x$2e2", "x$2ee"] {
        assert_eq!(decode(text), None, "{text}");
    }
}

#[test]
fn decode_accepts_only_the_encoded_texts() {
    for text in [
        "add",
        "x$0k",
        "add$0k$1v",
        "x$05",
        "x$0n",
        "x$2b",
        "x$0h",
        "x$0hA",
        "x$$y",
        "x$",
        "5$x",
        "",
        "x$0clkx",
    ] {
        assert_eq!(decode(text), None, "{text}");
    }
    assert_eq!(
        decode("x$0ret"),
        Some(name("x", vec![Field::Role(Role::Ret)]))
    );
}

/// A path shares its frame. Its name lists the fields from the outside in.
#[test]
fn a_path_shares_its_frame() {
    let texts = vec!["i".to_owned(), "r".to_owned()];
    let mut paths = Paths::default();
    let i = paths.child(None, 0);
    let frame = paths.push(i, Step::Int(int("2")));
    let r = paths.child(Some(frame), 1);
    assert_eq!(
        paths.name(r, &texts),
        name("i", vec![Field::Int(int("2")), Field::User("r".into())])
    );
    assert_eq!(paths.name(i, &texts), name("i", vec![]));
}

fn id(module: &str, args: Vec<Value>) -> InstantiationId {
    InstantiationId::root(module.to_owned(), args)
}

fn emitted(i: &InstantiationId) -> String {
    emitted_in(i, &Types::default())
}

fn emitted_in(i: &InstantiationId, tys: &Types) -> String {
    encode(&module_name(sha16, i, &i.serialize(tys)))
}

fn uint(w: u32, v: u64) -> Value {
    Value::UInt(crate::int::finite(w, v).unwrap())
}

fn sint(w: u32, v: u64) -> Value {
    Value::SInt(crate::int::finite(w, v).unwrap())
}

#[test]
fn the_readable_and_the_digest_module_names() {
    assert_eq!(
        emitted(&id("Counter", vec![Value::Int(int("8"))])),
        "Counter$8"
    );
    assert_eq!(
        emitted(&id("Fifo", vec![Value::Int(int("16")), Value::Bool(true)])),
        "Fifo$16$1b"
    );
    assert_eq!(emitted(&id("M", vec![Value::Int(int("-5"))])), "M$5n");
    assert_eq!(emitted(&id("Top", vec![])), "Top");
    assert_eq!(emitted(&id("add", vec![])), "add$0k");
    assert_eq!(
        emitted(&id("M", vec![Value::Str("a".into())])),
        format!("M$0h{}", sha16("(instantiation root M ((string \"a\")))"))
    );
    let mut tys = Types::default();
    let bool_ty = tys.mk(Ty::Bool);
    assert_eq!(
        emitted_in(&id("M", vec![Value::Type(bool_ty)]), &tys),
        format!("M$0h{}", sha16("(instantiation root M ((type bool)))"))
    );
}

/// A finite integer gives the token of its integer value, so `C(1)` and `C(UInt[8](1))` share
/// one name. A negative `SInt` value gets `n`. A magnitude of `2^256` or more has no token.
#[test]
fn a_finite_integer_gives_the_token_of_its_value() {
    assert_eq!(emitted(&id("C", vec![uint(8, 1)])), "C$1");
    assert_eq!(
        module_name(sha16, &id("C", vec![uint(8, 1)]), ""),
        module_name(sha16, &id("C", vec![Value::Int(int("1"))]), "")
    );
    assert_eq!(emitted(&id("C", vec![sint(8, 251)])), "C$5n");
    assert_eq!(
        emitted(&id("C", vec![sint(8, 0), uint(1, 1), Value::Bool(true)])),
        "C$0$1$1b"
    );
    let wide = |k: u32| {
        let two = Int::from_u64(1).shl(u64::from(k));
        two.sub(&Int::from_u64(1))
    };
    let finite = |w: u32, n: &Int| n.to_finite(w).unwrap();
    assert_eq!(
        readable(&Value::UInt(finite(300, &wide(256)))).map(|f| f.encode()),
        Some(wide(256).to_string())
    );
    assert!(readable(&Value::UInt(finite(300, &Int::from_u64(1).shl(256)))).is_none());
    assert!(readable(&Value::UInt(finite(300, &wide(300)))).is_none());
    assert!(emitted(&id("C", vec![Value::UInt(finite(300, &wide(300)))])).starts_with("C$0h"));
    let minus = |n: &Int| Value::SInt(finite(300, &n.neg()));
    assert!(readable(&minus(&wide(256))).is_some());
    assert!(readable(&minus(&Int::from_u64(1).shl(256))).is_none());
}

/// The 64-byte limit: a name of 64 bytes stays readable, and one of 65 bytes takes the
/// digest. The limit holds also without arguments.
#[test]
fn the_limit_of_the_readable_form() {
    let long = |n: usize| "a".repeat(n);
    let five = || vec![Value::Int(int("5"))];
    assert_eq!(emitted(&id(&long(62), five())), format!("{}$5", long(62)));
    assert_eq!(
        emitted(&id(&long(63), five())),
        format!(
            "{}$0h{}",
            long(63),
            sha16(&format!("(instantiation root {} ((int 5)))", long(63)))
        )
    );
    assert_eq!(emitted(&id(&long(64), vec![])), long(64));
    assert!(emitted(&id(&long(65), vec![])).starts_with(&format!("{}$0h", long(65))));
    let pow10 = |k: usize| int(&format!("1{}", "0".repeat(k)));
    assert_eq!(
        emitted(&id("M", vec![Value::Int(pow10(61))])),
        format!("M$1{}", "0".repeat(61))
    );
    assert!(emitted(&id("M", vec![Value::Int(pow10(62))])).starts_with("M$0h"));
    let pow2 = Int::from_u64(1).shl(300);
    assert!(emitted(&id("M", vec![Value::Int(pow2)])).starts_with("M$0h"));
    // A keyword module without arguments keeps the readable form.
    assert!(module_name(sha16, &id("add", vec![]), "").rest.is_empty());
}

/// The sizes that the charges read equal the lengths of the texts.
#[test]
fn the_sizes_equal_the_lengths() {
    let mut tys = Types::default();
    let uint8 = tys.mk(Ty::UInt(8));
    let ids = [
        id("C", vec![]),
        id("Counter", vec![Value::Int(int("8")), Value::Bool(true)]),
        id(
            "M",
            vec![Value::Str("a\"b\n".into()), Value::Int(int("-5"))],
        ),
        id("M", vec![Value::Type(uint8), uint(8, 3), sint(4, 15)]),
    ];
    for i in &ids {
        assert_eq!(i.serialized_len(&tys), i.serialize(&tys).len() as u64);
        let n = module_name(sha16, i, &i.serialize(&tys));
        assert_eq!(n.byte_size(), encode(&n).len() as u64);
    }
}

/// Each emitted name is a legal core name with the round trip.
#[test]
fn each_emitted_name_is_legal() {
    for i in [
        id("Counter", vec![Value::Int(int("8"))]),
        id("add", vec![]),
        id("M", vec![Value::Str("x".into())]),
        id(&"a".repeat(70), vec![]),
    ] {
        let n = module_name(sha16, &i, &i.serialize(&Types::default()));
        assert!(legal(&n) && round_trip(&n), "{n:?}");
    }
}

fn arb_user() -> impl Strategy<Value = String> {
    prop_oneof![
        "[A-Za-z_][A-Za-z0-9_]{0,6}",
        proptest::sample::select(KEYWORDS.to_vec()).prop_map(str::to_owned),
    ]
}

fn arb_field() -> impl Strategy<Value = Field> {
    prop_oneof![
        arb_user().prop_map(Field::User),
        any::<i64>().prop_map(|n| Field::Int(if n < 0 {
            Int::from_u64(n.unsigned_abs()).neg()
        } else {
            Int::from_u64(n.unsigned_abs())
        })),
        any::<u64>().prop_map(Field::Call),
        any::<u64>().prop_map(Field::Version),
        any::<bool>().prop_map(Field::Bool),
        "[0-9a-f]{1,16}".prop_map(Field::Digest),
        any::<u64>().prop_map(Field::Temp),
        any::<u64>().prop_map(|k| Field::Elem(Int::from_u64(k))),
        any::<u64>().prop_map(|k| Field::Elem(Int::from_u64(k).shl(64))),
        any::<u32>().prop_map(Field::Family),
        (any::<u64>(), any::<u64>(), any::<u64>()).prop_map(|(a, b, c)| Field::Release(a, b, c)),
        proptest::sample::select(ROLES.to_vec()).prop_map(Field::Role),
    ]
}

proptest! {
    #[test]
    fn the_round_trip_on_random_names(
        head in arb_user(),
        rest in proptest::collection::vec(arb_field(), 0..5),
    ) {
        let p = Name { head, rest };
        prop_assert!(p.valid());
        prop_assert!(round_trip(&p));
        prop_assert!(legal(&p));
        prop_assert_eq!(p.byte_size(), encode(&p).len() as u64);
    }
}

/// The version field of a package prefix (section 7.2). It is the only made field that ends in
/// `r` and holds `_`, so `decode` reads it back. Each number has no leading zero.
#[test]
fn the_version_field() {
    assert_eq!(Field::Release(1, 8, 0).encode(), "1_8_0r");
    assert_eq!(
        decode("axi$1_8_0r$0h3f2a9c0b1d4e5f60$Fifo$16"),
        Some(name(
            "axi",
            vec![
                Field::Release(1, 8, 0),
                Field::Digest("3f2a9c0b1d4e5f60".to_owned()),
                Field::User("Fifo".to_owned()),
                Field::Int(int("16")),
            ]
        ))
    );
    for bad in [
        "x$1_8r",
        "x$1_8_0",
        "x$01_8_0r",
        "x$1_08_0r",
        "x$1_8_00r",
        "x$1__0r",
        "x$1_8_0rr",
        "x$1_8_0_1r",
    ] {
        assert_eq!(decode(bad), None, "{bad}");
    }
    assert_eq!(
        decode("x$_1_8_0r"),
        Some(name("x", vec![Field::User("_1_8_0r".to_owned())]))
    );
}

fn package_id(name: &str, version: &str, source: &str, digest: char) -> package::PackageId {
    package::PackageId {
        name: name.to_owned(),
        version: version.to_owned(),
        source: source.to_owned(),
        digest: digest.to_string().repeat(64),
    }
}

fn axi() -> package::PackageId {
    package_id("axi", "1.8.0", "registry+main", 'a')
}

/// The prefix of a package (section 7.1): the package name, the version field, and the digest
/// of the serialization of the `PackageId`. A suffix of the version goes only into the digest.
/// Two sources of one name and version give equal readable fields and other digests.
#[test]
fn the_prefix_of_a_package() {
    let axi = axi();
    let rc = package_id("axi", "1.8.0-rc1", "registry+main", 'a');
    let fork = package_id("axi", "1.8.0", "path+fork", 'a');
    let big = package_id("big", "18446744073709551615.0.12+build.5", "s", 'c');
    assert_eq!(
        axi.serialize(),
        format!(
            "(package \"axi\" \"1.8.0\" \"registry+main\" {})",
            "a".repeat(64)
        )
    );
    assert_eq!(
        Prefix::of(sha16, &axi),
        Prefix {
            name: "axi".to_owned(),
            fields: vec![
                Field::Release(1, 8, 0),
                Field::Digest(sha16(&axi.serialize()))
            ],
        }
    );
    let first = |p: &package::PackageId| Prefix::of(sha16, p).fields[0].clone();
    assert_eq!(first(&rc), Field::Release(1, 8, 0));
    assert_ne!(Prefix::of(sha16, &rc), Prefix::of(sha16, &axi));
    assert_eq!(first(&big), Field::Release(u64::MAX, 0, 12));
    assert_eq!(first(&fork), first(&axi));
    assert_ne!(Prefix::of(sha16, &fork), Prefix::of(sha16, &axi));
}

/// A test digest function that maps each text to one digest.
fn collide(_: &str) -> String {
    "0000000000000000".to_owned()
}

/// A test digest function can make two prefixes equal: then only `S019` tells them apart.
#[test]
fn a_test_digest_makes_two_prefixes_equal() {
    let fork = package_id("axi", "1.8.0", "path+fork", 'a');
    assert_eq!(Prefix::of(collide, &fork), Prefix::of(collide, &axi()));
}

/// A module of a dependency: the prefix, then the readable form or the digest form. The limit
/// of 64 bytes applies to the module name and its arguments without the prefix.
#[test]
fn a_module_of_a_dependency_gets_the_prefix() {
    let pre = Prefix::of(sha16, &axi());
    let head = format!("axi$1_8_0r$0h{}", sha16(&axi().serialize()));
    let prefixed = |m: &str, args: Vec<Value>, serial: &str| {
        let i = InstantiationId::of_package(1, m.to_owned(), args);
        encode(&pre.before(module_name(sha16, &i, serial)))
    };
    let five = || vec![Value::Int(int("5"))];
    assert_eq!(
        prefixed("Fifo", vec![Value::Int(int("16"))], ""),
        format!("{head}$Fifo$16")
    );
    assert_eq!(prefixed("Top", vec![], ""), format!("{head}$Top"));
    assert_eq!(prefixed("add", vec![], ""), format!("{head}$add"));
    assert_eq!(
        prefixed("M", vec![Value::Str("a".into())], "S"),
        format!("{head}$M$0h{}", sha16("S"))
    );
    let long = |n: usize| "a".repeat(n);
    assert_eq!(
        prefixed(&long(62), five(), ""),
        format!("{head}${}$5", long(62))
    );
    assert!(prefixed(&long(63), five(), "S").ends_with(&format!("{}$0h{}", long(63), sha16("S"))));
}

/// Each prefixed name is legal, reads back, and has the byte size that the charge reads.
#[test]
fn each_prefixed_name_is_legal() {
    let packages = [
        axi(),
        package_id("axi", "1.8.0-rc1", "registry+main", 'a'),
        package_id("axi", "1.8.0", "path+fork", 'a'),
        package_id("big", "18446744073709551615.0.12+build.5", "s", 'c'),
    ];
    let mut tys = Types::default();
    let bool_ty = tys.mk(Ty::Bool);
    for p in &packages {
        let pre = Prefix::of(sha16, p);
        for i in [
            InstantiationId::of_package(
                1,
                "Fifo".into(),
                vec![Value::Int(int("16")), Value::Bool(true)],
            ),
            InstantiationId::of_package(1, "add".into(), vec![]),
            InstantiationId::of_package(1, "M".into(), vec![Value::Type(bool_ty)]),
            InstantiationId::of_package(1, "a".repeat(70), vec![]),
        ] {
            let n = pre.before(module_name(sha16, &i, "S"));
            assert!(legal(&n) && round_trip(&n), "{n:?}");
            assert_eq!(n.byte_size(), encode(&n).len() as u64);
        }
    }
}
