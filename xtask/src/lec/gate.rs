// SPDX-License-Identifier: Apache-2.0
//! The edge gate of spec section 8.1. `--externalize-registers` takes a
//! single clock port, and it drops the clock of each register. The gate
//! makes each clock port of the top an edge bit, clocks each register with
//! one new port, and puts the edge bit into the next value of the register.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use backend_circt::names;

use super::mlir::{self, Dir};

const CLOCK: &str = "!seq.clock";

/// The operations of `hw` and `seq` that hold no state, besides each
/// operation of `comb`. Each other operation, of any dialect, can hold
/// state, so the gate refuses it. `hw.instance` is not on the list: after
/// the flattening, the top has no instance.
const STATELESS: [&str; 15] = [
    "hw.aggregate_constant",
    "hw.array_concat",
    "hw.array_create",
    "hw.array_get",
    "hw.array_inject",
    "hw.array_slice",
    "hw.bitcast",
    "hw.constant",
    "hw.output",
    "hw.wire",
    "seq.clock_inv",
    "seq.clock_mux",
    "seq.const_clock",
    "seq.from_clock",
    "seq.to_clock",
];

/// `mlir`, the output of `circt-opt` after step 4 of spec section 8.1, with
/// the edge gate on the module `top`. Each clock port of `top` becomes an
/// `i1` edge bit with the same name. The new port `clk$$lec` clocks each
/// register, and the next value of a register `r` with the clock `c`, the
/// next value `n`, and the optional reset `(s, v)` becomes
/// `mux(c, mux(s, v, n), r)`. Each other form of state is an error, so the
/// gate never hides a clock.
pub fn gate(mlir: &str, top: &str) -> Result<Gated> {
    let lines: Vec<&str> = mlir.lines().collect();
    let start = lines
        .iter()
        .position(|l| {
            let l = l.trim_start();
            mlir::declares(l, top) && l.ends_with('{')
        })
        .with_context(|| format!("no module `{top}` with a body in the MLIR"))?;
    let indent = &lines[start][..lines[start].len() - lines[start].trim_start().len()];
    let close = format!("{indent}}}");
    let end = lines[start + 1..]
        .iter()
        .position(|l| *l == close)
        .map(|i| start + 1 + i)
        .with_context(|| format!("the module `{top}` does not end"))?;
    let mut header = header(lines[start])?;
    let body = &lines[start + 1..end];
    let clock = format!("%{}", names::lec_clock());
    ensure!(
        !body.iter().any(|l| values(l).contains(&clock.as_str())),
        "the top `{top}` already has the value `{clock}`"
    );
    let (gated, clocked) = gated_body(body, &header.clocks, &clock, top)?;
    let clocks = clocked.iter().map(|v| header.clocks[*v].clone()).collect();
    if !clocked.is_empty() {
        header.entries.insert(0, format!("in {clock} : {CLOCK}"));
    }
    let header = format!(
        "{}{}{}",
        header.before,
        header.entries.join(", "),
        header.after
    );
    let mut out: Vec<&str> = lines[..start].to_vec();
    out.push(&header);
    out.extend(gated.iter().map(String::as_str));
    out.extend(&lines[end..]);
    let mut out = out.join("\n");
    if mlir.ends_with('\n') {
        out.push('\n');
    }
    Ok(Gated { mlir: out, clocks })
}

/// The gated MLIR, and the names of the top ports that clock a register.
/// The gate makes each clock port an `i1`, so the names keep the role of
/// each port for the comparison of the two sides (spec section 8.1).
#[derive(Debug)]
pub struct Gated {
    pub mlir: String,
    pub clocks: BTreeSet<String>,
}

/// The header of the top: the text before and after its port list, the
/// ports with each clock as an `i1`, and the port name of the value of each
/// clock port.
struct Header<'a> {
    before: &'a str,
    entries: Vec<String>,
    after: &'a str,
    clocks: BTreeMap<&'a str, String>,
}

fn header(line: &str) -> Result<Header<'_>> {
    let open = line.find('(').context("the top has no port list")?;
    let len = mlir::top_level(&line[open + 1..], ')').context("the port list does not end")?;
    let mut entries = Vec::new();
    let mut clocks = BTreeMap::new();
    let mut rest = &line[open + 1..open + 1 + len];
    while !rest.trim().is_empty() {
        let end = mlir::top_level(rest, ',').unwrap_or(rest.len());
        let entry = rest[..end].trim();
        let port = mlir::port(entry)?;
        match entry.rsplit_once(" : ") {
            Some((names, _)) if port.dir == Dir::In && port.ty == CLOCK => {
                let value = names["in ".len()..].split(' ').next().unwrap_or_default();
                clocks.insert(value, port.name.clone());
                entries.push(format!("{names} : i1"));
            }
            _ => entries.push(entry.to_owned()),
        }
        rest = rest.get(end + 1..).unwrap_or("");
    }
    Ok(Header {
        before: &line[..=open],
        entries,
        after: &line[open + 1 + len..],
        clocks,
    })
}

/// One operation of the body: its results, its name, and the text after the
/// name.
struct Op<'a> {
    results: Vec<&'a str>,
    name: &'a str,
    rest: &'a str,
}

fn op(line: &str) -> Option<Op<'_>> {
    let text = line.trim();
    if text.is_empty() {
        return None;
    }
    let (results, rest) = match text.split_once(" = ") {
        Some((results, rest)) if text.starts_with('%') => (
            results
                .split(", ")
                .map(|r| r.split(':').next().unwrap_or(r))
                .collect(),
            rest,
        ),
        _ => (Vec::new(), text),
    };
    let rest = rest.trim_start_matches('"');
    let len = rest
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '_'))
        .unwrap_or(rest.len());
    Some(Op {
        results,
        name: &rest[..len],
        rest: &rest[len..],
    })
}

/// A register in one of the forms that the gate accepts.
struct Register<'a> {
    result: &'a str,
    name: Option<&'a str>,
    next: &'a str,
    clock: &'a str,
    reset: Option<(&'a str, &'a str)>,
    ty: &'a str,
}

/// The register of `op`, or the reason that the gate refuses it.
fn register<'a>(op: &Op<'a>) -> Result<Register<'a>, String> {
    let [result] = op.results[..] else {
        return Err("a register with more than one result".to_owned());
    };
    let (body, ty) = op
        .rest
        .trim()
        .rsplit_once(" : ")
        .ok_or("a register without a type")?;
    let (body, mut name) = match body.trim_end().strip_suffix('}') {
        Some(rest) => {
            let (body, dict) = rest.rsplit_once('{').ok_or("an unbalanced attribute")?;
            let name = dict
                .strip_prefix("name = \"")
                .and_then(|n| n.strip_suffix('"'))
                .filter(|n| !n.contains('"'))
                .ok_or_else(|| format!("the attributes `{{{dict}}}`"))?;
            (body, Some(name))
        }
        None => (body, None),
    };
    let mut words: Vec<&str> = body.split([' ', ',']).filter(|w| !w.is_empty()).collect();
    if words.first() == Some(&"name") && words.len() > 1 {
        name = Some(words[1].trim_matches('"'));
        words.drain(..2);
    }
    let (next, clock, reset) = match (op.name, words.as_slice()) {
        ("seq.compreg", [n, c]) | ("seq.firreg", [n, "clock", c]) => (*n, *c, None),
        ("seq.compreg", [n, c, "reset", s, v]) => (*n, *c, Some((*s, *v))),
        ("seq.firreg", [_, "clock", _, "reset", "async", ..]) => {
            return Err("an asynchronous reset".to_owned());
        }
        ("seq.firreg", [_, "clock", _, "reset", ..]) => {
            return Err("a reset operand of a `seq.firreg`".to_owned());
        }
        ("seq.firreg", [_, "clock", _, "preset", ..]) => return Err("a preset".to_owned()),
        (_, words) => {
            let word = words.iter().find(|w| !w.starts_with('%')).unwrap_or(&"");
            return Err(format!("the operand `{word}`"));
        }
    };
    let mut operands = [next, clock]
        .into_iter()
        .chain(reset.into_iter().flat_map(|(s, v)| [s, v]));
    if let Some(word) = operands.find(|w| !w.starts_with('%')) {
        return Err(format!("the operand `{word}`"));
    }
    Ok(Register {
        result,
        name,
        next,
        clock,
        reset,
        ty,
    })
}

fn allowed(name: &str) -> bool {
    name.starts_with("comb.") || STATELESS.contains(&name)
}

/// The values that `text` uses, each with its `%`. Quoted text holds none.
fn values(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut quoted = false;
    for (i, c) in text.char_indices() {
        match c {
            '"' => quoted = !quoted,
            '%' if !quoted => {
                let rest = &text[i + 1..];
                let len = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || "_$.-".contains(c)))
                    .unwrap_or(rest.len());
                out.push(&text[i..=i + len]);
            }
            _ => {}
        }
    }
    out
}

fn refusal(line: &str, why: &str) -> anyhow::Error {
    anyhow::anyhow!("the edge gate cannot take `{}`: {why}", line.trim())
}

/// The gated lines of `body`, and the clock ports of its registers. The register
/// forms and the clocks come first, then the other users of a clock port.
fn gated_body<'a>(
    body: &[&'a str],
    clocks: &BTreeMap<&str, String>,
    clock: &str,
    top: &str,
) -> Result<(Vec<String>, BTreeSet<&'a str>)> {
    let ops: Vec<(&str, Option<Op<'a>>)> = body.iter().map(|&l| (l, op(l))).collect();
    let defs: BTreeMap<&str, &str> = ops
        .iter()
        .filter_map(|(_, op)| op.as_ref())
        .flat_map(|op| op.results.iter().map(|r| (*r, op.name)))
        .collect();
    let mut fresh = body
        .iter()
        .flat_map(|l| values(l))
        .filter_map(|v| v[1..].parse::<u64>().ok())
        .max()
        .map_or(0, |n| n + 1);
    let mut out = Vec::new();
    let mut uses = Vec::new();
    let mut clocked = BTreeSet::new();
    for (line, op) in &ops {
        let Some(op) = op else {
            out.push((*line).to_owned());
            continue;
        };
        if op.name == "seq.compreg" || op.name == "seq.firreg" {
            let reg = register(op).map_err(|why| refusal(line, &why))?;
            if !clocks.contains_key(reg.clock) {
                let why = match defs.get(reg.clock) {
                    Some(from) => format!(
                        "its clock `{}` comes from `{from}`, not from a clock port of the top \
                         `{top}`",
                        reg.clock
                    ),
                    None => format!(
                        "its clock `{}` is not a clock port of the top `{top}`",
                        reg.clock
                    ),
                };
                return Err(refusal(line, &why));
            }
            let indent = &line[..line.len() - line.trim_start().len()];
            let mut next = reg.next.to_owned();
            if let Some((s, v)) = reg.reset {
                out.push(format!(
                    "{indent}%{fresh} = comb.mux {s}, {v}, {next} : {}",
                    reg.ty
                ));
                next = format!("%{fresh}");
                fresh += 1;
            }
            out.push(format!(
                "{indent}%{fresh} = comb.mux {}, {next}, {} : {}",
                reg.clock, reg.result, reg.ty
            ));
            let name = reg
                .name
                .map_or_else(String::new, |n| format!(" name \"{n}\""));
            out.push(format!(
                "{indent}{} = seq.compreg{name} %{fresh}, {clock} : {}",
                reg.result, reg.ty
            ));
            fresh += 1;
            clocked.insert(reg.clock);
            let mut data = vec![reg.next];
            data.extend(reg.reset.into_iter().flat_map(|(s, v)| [s, v]));
            uses.push((*line, data));
        } else if !allowed(op.name) {
            return Err(refusal(
                line,
                &format!(
                    "`{}` is not on the allow list of the gate, so it can hold state, and the \
                     gate takes only `seq.compreg` and `seq.firreg` as state",
                    op.name
                ),
            ));
        } else {
            out.push((*line).to_owned());
            uses.push((*line, values(op.rest)));
        }
    }
    for (line, used) in uses {
        if let Some(port) = used.iter().find(|v| clocks.contains_key(*v)) {
            return Err(refusal(
                line,
                &format!("it uses the clock port `{port}`, and only the clock of a register may"),
            ));
        }
    }
    Ok((out, clocked))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The output of `circt-opt` with the ports `ports` and the body `body`
    /// in the module `top`, and a module `sub` that the gate leaves alone.
    fn module(ports: &str, body: &str) -> String {
        format!(
            "module {{\n  hw.module @sub(in %clk : !seq.clock) {{\n    hw.output\n  }}\n  \
             hw.module @top({ports}) {{\n{body}  }}\n}}\n"
        )
    }

    const PORTS: &str = "in %clk : !seq.clock, in %rst : i1, in %a : i4, out q : i4";
    const GATED: &str =
        "in %clk$$lec : !seq.clock, in %clk : i1, in %rst : i1, in %a : i4, out q : i4";

    const GATED_WITHOUT_REGISTER: &str = "in %clk : i1, in %rst : i1, in %a : i4, out q : i4";

    fn gated(body: &str) -> String {
        gate(&module(PORTS, body), "top").unwrap().mlir
    }

    fn refused(body: &str) -> String {
        format!("{:#}", gate(&module(PORTS, body), "top").unwrap_err())
    }

    #[test]
    fn a_compreg_takes_the_edge_bit() {
        let body = "    %0 = comb.add %reg$$r, %a : i4\n    \
                    %reg$$r = seq.compreg %0, %clk : i4  \n    \
                    hw.output %reg$$r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.add %reg$$r, %a : i4\n    \
                 %1 = comb.mux %clk, %0, %reg$$r : i4\n    \
                 %reg$$r = seq.compreg %1, %clk$$lec : i4\n    \
                 hw.output %reg$$r : i4\n"
            )
        );
    }

    #[test]
    fn a_compreg_with_a_reset_takes_the_reset_inside_the_edge() {
        let body = "    %c3_i4 = hw.constant 3 : i4\n    \
                    %reg$$s = seq.compreg %a, %clk reset %rst, %c3_i4 : i4  \n    \
                    hw.output %reg$$s : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %c3_i4 = hw.constant 3 : i4\n    \
                 %0 = comb.mux %rst, %c3_i4, %a : i4\n    \
                 %1 = comb.mux %clk, %0, %reg$$s : i4\n    \
                 %reg$$s = seq.compreg %1, %clk$$lec : i4\n    \
                 hw.output %reg$$s : i4\n"
            )
        );
    }

    #[test]
    fn a_compreg_keeps_its_name() {
        let body = "    %m2Freg$$mem = seq.compreg name \"m/reg$$mem\" %a, %clk : i4  \n    \
                    hw.output %m2Freg$$mem : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %m2Freg$$mem : i4\n    \
                 %m2Freg$$mem = seq.compreg name \"m/reg$$mem\" %0, %clk$$lec : i4\n    \
                 hw.output %m2Freg$$mem : i4\n"
            )
        );
    }

    #[test]
    fn a_firreg_becomes_a_compreg() {
        let body = "    %r = seq.firreg %a clock %clk : i4\n    hw.output %r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %r : i4\n    \
                 %r = seq.compreg %0, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    #[test]
    fn a_firreg_keeps_its_name() {
        let body = "    %u2Freg$$b$$a = seq.firreg %a clock %clk {name = \"u/reg$$b$$a\"} : i4\n    \
                    hw.output %u2Freg$$b$$a : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %0 = comb.mux %clk, %a, %u2Freg$$b$$a : i4\n    \
                 %u2Freg$$b$$a = seq.compreg name \"u/reg$$b$$a\" %0, %clk$$lec : i4\n    \
                 hw.output %u2Freg$$b$$a : i4\n"
            )
        );
    }

    #[test]
    fn a_fresh_value_follows_the_highest_number() {
        let body = "    %7 = comb.add %r, %a : i4\n    \
                    %r = seq.firreg %7 clock %clk : i4\n    hw.output %r : i4\n";
        assert_eq!(
            gated(body),
            module(
                GATED,
                "    %7 = comb.add %r, %a : i4\n    \
                 %8 = comb.mux %clk, %7, %r : i4\n    \
                 %r = seq.compreg %8, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    /// The mismatch of #296: one side has no register, so its clock port
    /// stays an `i1` after `--prepare-for-bmc`.
    #[test]
    fn a_clock_port_without_a_register_becomes_an_edge_bit() {
        let body = "    hw.output %a : i4\n";
        assert_eq!(
            gated(body),
            module("in %clk : i1, in %rst : i1, in %a : i4, out q : i4", body)
        );
    }

    #[test]
    fn a_top_without_a_clock_port_stays_the_same() {
        let text = module("in %a : i4, out q : i4", "    hw.output %a : i4\n");
        assert_eq!(gate(&text, "top").unwrap().mlir, text);
    }

    /// Each register takes the edge bit of its own clock port, and the one
    /// port `clk$$lec` clocks both.
    #[test]
    fn each_register_takes_the_edge_bit_of_its_clock() {
        let text = module(
            "in %clk_a : !seq.clock, in %clk_b : !seq.clock, in %rst : i1, in %a : i4, \
             out q : i4",
            "    %c0_i4 = hw.constant 0 : i4\n    \
             %reg$$a = seq.compreg %a, %clk_a : i4  \n    \
             %reg$$b = seq.compreg %reg$$a, %clk_b reset %rst, %c0_i4 : i4  \n    \
             %r = seq.firreg %reg$$b clock %clk_a : i4\n    \
             hw.output %r : i4\n",
        );
        assert_eq!(
            gate(&text, "top").unwrap().mlir,
            module(
                "in %clk$$lec : !seq.clock, in %clk_a : i1, in %clk_b : i1, in %rst : i1, \
                 in %a : i4, out q : i4",
                "    %c0_i4 = hw.constant 0 : i4\n    \
                 %0 = comb.mux %clk_a, %a, %reg$$a : i4\n    \
                 %reg$$a = seq.compreg %0, %clk$$lec : i4\n    \
                 %1 = comb.mux %rst, %c0_i4, %reg$$a : i4\n    \
                 %2 = comb.mux %clk_b, %1, %reg$$b : i4\n    \
                 %reg$$b = seq.compreg %2, %clk$$lec : i4\n    \
                 %3 = comb.mux %clk_a, %reg$$b, %r : i4\n    \
                 %r = seq.compreg %3, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    /// A clock port that drives no register still becomes an edge bit, so
    /// both sides have the same ports.
    #[test]
    fn each_clock_port_becomes_an_edge_bit() {
        let text = module(
            "in %clk_a : !seq.clock, in %clk_b : !seq.clock, in %a : i4, out q : i4",
            "    %r = seq.firreg %a clock %clk_b : i4\n    hw.output %r : i4\n",
        );
        assert_eq!(
            gate(&text, "top").unwrap().mlir,
            module(
                "in %clk$$lec : !seq.clock, in %clk_a : i1, in %clk_b : i1, in %a : i4, \
                 out q : i4",
                "    %0 = comb.mux %clk_b, %a, %r : i4\n    \
                 %r = seq.compreg %0, %clk$$lec : i4\n    \
                 hw.output %r : i4\n"
            )
        );
    }

    /// Only the ports that clock a register are in the names, so a port
    /// that clocks nothing and a data port are not.
    #[test]
    fn the_gate_names_the_ports_that_clock_a_register() {
        let text = module(
            "in %clk_a : !seq.clock, in %clk_b : !seq.clock, in %d : i1, in %a : i4, \
             out q : i4",
            "    %r = seq.firreg %a clock %clk_b : i4\n    hw.output %r : i4\n",
        );
        let gated = gate(&text, "top").unwrap();
        assert_eq!(gated.clocks, BTreeSet::from(["clk_b".to_owned()]));
        let text = module(
            "in %clk : !seq.clock, in %a : i4, out q : i4",
            "    hw.output %a : i4\n",
        );
        assert!(gate(&text, "top").unwrap().clocks.is_empty());
    }

    #[test]
    fn another_user_of_a_second_clock_port_is_refused() {
        let text = module(
            "in %clk_a : !seq.clock, in %clk_b : !seq.clock, in %a : i4, out q : i4",
            "    %r = seq.firreg %a clock %clk_a : i4\n    \
             %0 = seq.from_clock %clk_b\n    hw.output %r : i4\n",
        );
        assert_eq!(
            format!("{:#}", gate(&text, "top").unwrap_err()),
            "the edge gate cannot take `%0 = seq.from_clock %clk_b`: it uses the clock port \
             `%clk_b`, and only the clock of a register may"
        );
    }

    #[test]
    fn an_inverted_clock_is_refused() {
        let error = refused(
            "    %0 = seq.clock_inv %clk\n    \
             %rn = seq.firreg %a clock %0 : i4\n    hw.output %rn : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%rn = seq.firreg %a clock %0 : i4`: its clock `%0` \
             comes from `seq.clock_inv`, not from a clock port of the top `top`"
        );
    }

    #[test]
    fn a_clock_made_from_logic_is_refused() {
        let error = refused(
            "    %0 = seq.from_clock %clk\n    %1 = comb.xor %0, %rst : i1\n    \
             %2 = seq.to_clock %1\n    \
             %reg$$r = seq.compreg %a, %2 : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg %a, %2 : i4`: its clock `%2` \
             comes from `seq.to_clock`, not from a clock port of the top `top`"
        );
    }

    #[test]
    fn an_asynchronous_reset_is_refused() {
        let error = refused(
            "    %c3_i4 = hw.constant 3 : i4\n    \
             %ra = seq.firreg %a clock %clk reset async %rst, %c3_i4 : i4\n    \
             hw.output %ra : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%ra = seq.firreg %a clock %clk reset async %rst, \
             %c3_i4 : i4`: an asynchronous reset"
        );
    }

    #[test]
    fn a_reset_operand_of_a_firreg_is_refused() {
        let error = refused(
            "    %c3_i4 = hw.constant 3 : i4\n    \
             %rs = seq.firreg %a clock %clk reset sync %rst, %c3_i4 : i4\n    \
             hw.output %rs : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%rs = seq.firreg %a clock %clk reset sync %rst, \
             %c3_i4 : i4`: a reset operand of a `seq.firreg`"
        );
    }

    #[test]
    fn another_operand_of_a_compreg_is_refused() {
        let error = refused(
            "    %reg$$r = seq.compreg %a, %clk initial %rst : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg %a, %clk initial %rst : i4`: \
             the operand `initial`"
        );
    }

    #[test]
    fn a_preset_is_refused() {
        let error =
            refused("    %rp = seq.firreg %a clock %clk preset 3 : i4\n    hw.output %rp : i4\n");
        assert_eq!(
            error,
            "the edge gate cannot take `%rp = seq.firreg %a clock %clk preset 3 : i4`: \
             a preset"
        );
    }

    #[test]
    fn a_register_with_a_clock_enable_is_refused() {
        let error = refused(
            "    %reg$$r = seq.compreg.ce %a, %clk, %rst : i4\n    hw.output %reg$$r : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%reg$$r = seq.compreg.ce %a, %clk, %rst : i4`: \
             `seq.compreg.ce` is not on the allow list of the gate, so it can hold state, \
             and the gate takes only `seq.compreg` and `seq.firreg` as state"
        );
    }

    #[test]
    fn another_operation_that_holds_state_is_refused() {
        let error = refused(
            "    %m = seq.firmem 0, 1, undefined, undefined : <4 x 4>\n    \
             hw.output %a : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%m = seq.firmem 0, 1, undefined, undefined : <4 x 4>`: \
             `seq.firmem` is not on the allow list of the gate, so it can hold state, and the \
             gate takes only `seq.compreg` and `seq.firreg` as state"
        );
    }

    #[test]
    fn an_operation_of_an_unknown_dialect_is_refused() {
        let error = refused("    %0 = foo.bar %a : i4\n    hw.output %0 : i4\n");
        assert_eq!(
            error,
            "the edge gate cannot take `%0 = foo.bar %a : i4`: `foo.bar` is not on the allow \
             list of the gate, so it can hold state, and the gate takes only `seq.compreg` and \
             `seq.firreg` as state"
        );
    }

    #[test]
    fn an_instance_is_refused() {
        let error = refused(
            "    %u.y = hw.instance \"u\" @sub(clk: %c: !seq.clock) -> ()\n    hw.output %a : i4\n",
        );
        assert!(
            error.contains("`hw.instance` is not on the allow list"),
            "{error}"
        );
    }

    #[test]
    fn the_operations_on_the_allow_list_stay() {
        let body = "    %c0_i2 = hw.constant 0 : i2\n    \
                    %0 = hw.array_create %a, %a : i4\n    \
                    %1 = hw.array_get %0[%c0_i2] : !hw.array<2xi4>, i2\n    \
                    %2 = comb.add %1, %a : i4\n    \
                    hw.output %2 : i4\n";
        assert_eq!(gated(body), module(GATED_WITHOUT_REGISTER, body));
    }

    #[test]
    fn another_user_of_a_clock_port_is_refused() {
        let error = refused(
            "    %0 = seq.from_clock %clk\n    %1 = comb.concat %0, %0, %0, %0 : i1, i1, i1, i1\n    \
             hw.output %1 : i4\n",
        );
        assert_eq!(
            error,
            "the edge gate cannot take `%0 = seq.from_clock %clk`: it uses the clock port \
             `%clk`, and only the clock of a register may"
        );
    }

    #[test]
    fn a_clock_port_as_a_next_value_is_refused() {
        let error =
            refused("    %r = seq.firreg %clk clock %clk : !seq.clock\n    hw.output %a : i4\n");
        assert_eq!(
            error,
            "the edge gate cannot take `%r = seq.firreg %clk clock %clk : !seq.clock`: it uses \
             the clock port `%clk`, and only the clock of a register may"
        );
    }
}
