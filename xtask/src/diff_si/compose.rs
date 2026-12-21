// SPDX-License-Identifier: Apache-2.0
//! A core design with two or three clocks for the lift mode. Each part is a
//! design with one clock or none. The top `top` instantiates the top of each
//! part with the clock and the reset of the part, and it connects no part to
//! another part. Thus no value crosses a clock, and the source accepts the
//! lift ([ADR 0040](../../../doc/adr/0040-domains-are-values-and-cross-only-at-an-extern.md)).
//!
//! Part `k` has the clock `dK`, the reset `rK`, and then its data ports with
//! the prefix `pK`. Each clock is followed by its reset, as `d$0clk`,
//! `d$0rst` in the front-end spec, section 7.5. The lift reads a domain from
//! this order. The modules of the part have the prefix `pK` too.

use core_ir::ast::{Conn, Design, Dir, Expr, Item, Module, Name, Num, Port, Stmt, Ty};
use core_ir::diag::Span;
use core_ir::r#gen::RESET;

fn name(text: String) -> Name {
    Name {
        text,
        span: Span::default(),
    }
}

fn port(dir: Dir, name: Name, ty: Ty) -> Port {
    Port {
        dir,
        name,
        ty,
        span: Span::default(),
    }
}

/// The top module of `design`.
fn top(design: &Design) -> Option<&Module> {
    design.items.iter().find_map(|item| match item {
        Item::Module(m) if m.name.text == design.top.text => Some(m),
        _ => None,
    })
}

fn is_clocked(m: &Module) -> bool {
    m.ports.iter().any(|p| p.ty == Ty::Clock)
}

/// The design that holds each of `parts` below one top.
pub(super) fn design(parts: &[&Design]) -> Design {
    let mut items = Vec::new();
    let mut pins = Vec::new();
    let mut stmts = Vec::new();
    for (k, part) in parts.iter().enumerate() {
        let prefixed = |text: &str| name(format!("p{k}{text}"));
        let (clock, reset) = (name(format!("d{k}")), name(format!("r{k}")));
        let bit = Ty::Bits(Num {
            value: 1,
            span: Span::default(),
        });
        pins.push(port(Dir::Input, clock.clone(), Ty::Clock));
        pins.push(port(Dir::Input, reset.clone(), bit));
        for item in &part.items {
            items.push(match item {
                Item::Module(m) => {
                    let mut m = m.clone();
                    m.name = prefixed(&m.name.text);
                    for s in &mut m.stmts {
                        if let Stmt::Inst { module, .. } = s {
                            *module = prefixed(&module.text);
                        }
                    }
                    Item::Module(m)
                }
                Item::Extern(e) => Item::Extern(e.clone()),
            });
        }
        let Some(child) = top(part) else { continue };
        let inst = name(format!("u{k}"));
        let mut conns = Vec::new();
        let mut assigns = Vec::new();
        for p in &child.ports {
            let outer = match p.ty {
                Ty::Clock => clock.clone(),
                Ty::Bits(_) if is_clocked(child) && p.name.text == RESET => reset.clone(),
                Ty::Bits(_) => {
                    let outer = prefixed(&p.name.text);
                    pins.push(port(p.dir, outer.clone(), p.ty));
                    outer
                }
            };
            match p.dir {
                Dir::Input => conns.push(Conn {
                    port: p.name.clone(),
                    expr: Expr::Ref(outer),
                    span: Span::default(),
                }),
                Dir::Output => assigns.push(Stmt::Assign {
                    out: outer,
                    expr: Expr::InstOut {
                        inst: inst.clone(),
                        port: p.name.clone(),
                        span: Span::default(),
                    },
                    span: Span::default(),
                }),
            }
        }
        stmts.push(Stmt::Inst {
            name: inst,
            module: prefixed(&child.name.text),
            conns,
            span: Span::default(),
        });
        stmts.extend(assigns);
    }
    let top = name("top".to_owned());
    items.push(Item::Module(Module {
        name: top.clone(),
        ports: pins,
        stmts,
        span: Span::default(),
    }));
    Design {
        top,
        items,
        span: Span::default(),
    }
}

/// The `in=` line of the design of [`design`] from one `in=` line for each
/// part, in the order of the parts. The reset of a part moves to the reset of
/// its clock. A part with no clock gets no reset.
pub(super) fn line(parts: &[(&Design, &str)]) -> String {
    let mut entries = Vec::new();
    for (k, (part, line)) in parts.iter().enumerate() {
        let clocked = top(part).is_some_and(is_clocked);
        let inner = line.trim_start_matches("in=(").trim_end_matches(')');
        let words: Vec<&str> = inner.split_whitespace().collect();
        let mut reset = "0";
        let mut data = Vec::new();
        for [n, value] in words.as_chunks::<2>().0 {
            if clocked && *n == RESET {
                reset = value;
            } else {
                data.push(format!("p{k}{n} {value}"));
            }
        }
        entries.push(format!("r{k} {reset}"));
        entries.extend(data);
    }
    format!("in=({})", entries.join(" "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::check::check;
    use core_ir::text::{parse, print};

    const CLOCKED: &str = "(design m1 (module m0 (input i0 (bits 2)) (output o0 (bits 2)) \
        (assign o0 i0)) (module m1 (input clk clock) (input i0 (bits 2)) (input rst (bits 1)) \
        (output o0 (bits 2)) (inst u0 m0 (i0 i0)) \
        (reg r0 (bits 2) clk (reset sync rst (const 2 1))) (next r0 u0.o0) (assign o0 r0)))";
    const PLAIN: &str = "(design m0 (module m0 (input rst (bits 3)) (output o0 (bits 3)) \
        (assign o0 rst)))";

    #[test]
    fn each_part_gets_a_clock_a_reset_and_its_ports() {
        let (clocked, plain) = (parse(CLOCKED).unwrap(), parse(PLAIN).unwrap());
        let design = design(&[&clocked, &plain]);
        let expected = "(design top \
            (module p0m0 (input i0 (bits 2)) (output o0 (bits 2)) (assign o0 i0)) \
            (module p0m1 (input clk clock) (input i0 (bits 2)) (input rst (bits 1)) \
            (output o0 (bits 2)) (inst u0 p0m0 (i0 i0)) \
            (reg r0 (bits 2) clk (reset sync rst (const 2 1))) (next r0 u0.o0) (assign o0 r0)) \
            (module p1m0 (input rst (bits 3)) (output o0 (bits 3)) (assign o0 rst)) \
            (module top (input d0 clock) (input r0 (bits 1)) (input p0i0 (bits 2)) \
            (output p0o0 (bits 2)) (input d1 clock) (input r1 (bits 1)) \
            (input p1rst (bits 3)) (output p1o0 (bits 3)) \
            (inst u0 p0m1 (clk d0) (i0 p0i0) (rst r0)) (assign p0o0 u0.o0) \
            (inst u1 p1m0 (rst p1rst)) (assign p1o0 u1.o0)))";
        assert_eq!(print(&design), print(&parse(expected).unwrap()));
        assert!(check(&design).is_ok());
        let lifted = srcgen::lift(&design, &[]).unwrap();
        assert_eq!(lifted.domains, 2);
        let top = lifted.text.split_once("module top()").unwrap().1;
        assert_eq!(
            top,
            " domains(d0, d1) {\n    input p0i0: UInt[2] in d0;\n    \
             input p1rst: UInt[3] in d0;\n    output p0o0: UInt[2] in d0;\n    \
             output p1o0: UInt[3] in d0;\n    instance u0 = p0m1() with { clock = d0 };\n    \
             instance u1 = p1m0();\n    u0.i0 := p0i0;\n    p0o0 := u0.o0;\n    \
             u1.rst := p1rst;\n    p1o0 := u1.o0;\n}\n"
        );
    }

    #[test]
    fn a_line_moves_the_reset_of_each_part_to_its_clock() {
        let (clocked, plain) = (parse(CLOCKED).unwrap(), parse(PLAIN).unwrap());
        assert_eq!(
            line(&[(&clocked, "in=(i0 3 rst 1)"), (&plain, "in=(rst 5)")]),
            "in=(r0 1 p0i0 3 r1 0 p1rst 5)"
        );
        assert_eq!(
            line(&[(&plain, "in=(rst 2)"), (&clocked, "in=(i0 0 rst 0)")]),
            "in=(r0 0 p0rst 2 r1 0 p1i0 0)"
        );
    }
}
