// SPDX-License-Identifier: Apache-2.0
//! The check of F55 on the arguments of an attachment (slice 6a, section 5.6), as Lean
//! `Elab.contractArg`: its forms, its work, and a value of any depth.

use super::contract_arg;
use crate::counters::{begin, last};
use crate::int::Int;
use crate::value::{Flags, Value};

const FLAGS: Flags = Flags {
    funcs: false,
    enums: false,
};

fn pair(a: Value, b: Value) -> Value {
    Value::Tuple(FLAGS, vec![a, b])
}

fn int(n: u64) -> Value {
    Value::Int(Int::from_u64(n))
}

#[test]
fn a_tuple_of_one_element_fails_alone_and_nested() {
    assert!(contract_arg(&pair(int(1), Value::Unit)));
    assert!(!contract_arg(&Value::Tuple(FLAGS, vec![int(1)])));
    let nested = pair(int(1), Value::Tuple(FLAGS, vec![Value::Bool(true)]));
    assert!(!contract_arg(&nested));
    assert!(contract_arg(&pair(int(1), Value::Str("s".to_owned()))));
}

/// The walk visits each part once, so its work is the number of parts of the value.
#[test]
fn the_walk_visits_each_part_once() {
    for n in [1u64, 10, 100, 1000] {
        let mut v = int(0);
        for k in 0..n {
            v = pair(v, int(k));
        }
        begin();
        assert!(contract_arg(&v));
        assert_eq!(last().attached, 2 * n + 1, "depth {n}");
    }
}

/// A value of any depth needs no call stack: the walk keeps its own stack.
#[test]
fn a_deep_value_needs_no_call_stack() {
    let mut v = int(0);
    for k in 0..1_000_000 {
        v = pair(v, int(k));
    }
    assert!(contract_arg(&v));
}
