// SPDX-License-Identifier: Apache-2.0
//! Random input lines for the top ports of a generated program. The map is
//! independent of `elab::vectors`, so that the oracle does not reuse the
//! code under test.

use crate::in_line;
use crate::program::{Ports, Scalar};
use num_bigint::{BigInt, BigUint};
use proptest::collection::vec;
use proptest::prelude::*;

/// `cycles` random `in=` lines for the top ports: the domain reset first for
/// a clocked top, with the bias of `core_ir::gen::resets`, then each input
/// in the order of `ports`, which is the layout order of spec 7.5. A top
/// with two or more domains gets the lines of `events`.
pub fn lines(ports: &Ports, cycles: usize) -> impl Strategy<Value = Vec<String>> + use<> {
    if ports.domains.len() > 1 {
        return events(ports, cycles);
    }
    let reset = ports.resets().pop();
    let names: Vec<String> = ports.inputs.iter().map(|(n, _)| n.clone()).collect();
    let values: Vec<BoxedStrategy<String>> =
        ports.inputs.iter().map(|(_, t)| port_value(*t)).collect();
    (core_ir::r#gen::resets(cycles), vec(values, cycles))
        .prop_map(move |(resets, rows)| {
            resets
                .into_iter()
                .zip(rows)
                .map(|(r, row)| {
                    let reset = reset.as_deref().map(|d| (d, r));
                    in_line(reset.as_slice(), names.iter().zip(row))
                })
                .collect()
        })
        .boxed()
}

/// The lines of a top with two or more domains (front-end spec 11.2, slice
/// 6b): the reset of each domain in clause order, each with the bias of
/// `core_ir::gen::resets`, then the inputs, then the event field. The event
/// of a line is empty, the edge of one domain, or the edge of each domain, as
/// the core `diff` draws it. Half of the full events have no field, which
/// gives each domain an edge too.
fn events(ports: &Ports, cycles: usize) -> BoxedStrategy<Vec<String>> {
    let domains = ports.domains.clone();
    let names: Vec<String> = ports.inputs.iter().map(|(n, _)| n.clone()).collect();
    let values: Vec<BoxedStrategy<String>> =
        ports.inputs.iter().map(|(_, t)| port_value(*t)).collect();
    let resets = vec(core_ir::r#gen::resets(cycles), domains.len());
    let events = vec((0..4u8, any::<prop::sample::Index>()), cycles);
    (resets, vec(values, cycles), events)
        .prop_map(move |(resets, rows, events)| {
            let lines = rows.into_iter().zip(events).enumerate();
            lines
                .map(|(i, (row, (kind, pick)))| {
                    let reset: Vec<(&str, bool)> = (domains.iter())
                        .zip(&resets)
                        .map(|(d, r)| (d.as_str(), r.get(i).copied().unwrap_or(false)))
                        .collect();
                    let edges: Vec<&String> = match kind {
                        0 => Vec::new(),
                        1 => vec![pick.get(&domains)],
                        _ => domains.iter().collect(),
                    };
                    let edges: Vec<String> = edges.iter().map(|d| format!("{d}$0clk")).collect();
                    let line = in_line(&reset, names.iter().zip(row));
                    // A line without the field has an edge in each domain.
                    if kind == 3 {
                        return line;
                    }
                    format!("{line} ev=({})", edges.join(" "))
                })
                .collect()
        })
        .boxed()
}

/// A random value of a port type, in decimal.
fn port_value(t: Scalar) -> BoxedStrategy<String> {
    match t {
        Scalar::Bool => any::<bool>().prop_map(|b| b.to_string()).boxed(),
        Scalar::UInt(w) | Scalar::SInt(w) => {
            let signed = matches!(t, Scalar::SInt(_));
            vec(any::<u8>(), w.div_ceil(8) as usize)
                .prop_map(move |bytes| {
                    let bits = BigUint::from_bytes_le(&bytes) & ((BigUint::from(1u8) << w) - 1u8);
                    let mut v = BigInt::from(bits);
                    if signed && v >= BigInt::from(1) << (w - 1) {
                        v -= BigInt::from(1) << w;
                    }
                    v.to_string()
                })
                .boxed()
        }
    }
}
