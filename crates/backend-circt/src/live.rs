// SPDX-License-Identifier: Apache-2.0
//! The live registers and `let` bindings of one module (spec section 7.3).
//!
//! A value is live when an output, an instance input, or a memory write port
//! reads it, also through other registers and bindings. The core IR has no
//! other observable effect. A register whose only readers are dead, itself
//! included, cannot change an output, so the lowering drops it. Thus a ring
//! of registers that only read each other is dead too.
//!
//! The lowering gives each `read` form one port of its memory, and the Lean
//! reference lowering gives it the same port. A register or a binding that
//! holds a `read` form thus stays, so the memory configurations do not change.

use core_ir::typed::{Expr, Module};

/// The liveness of the registers and the bindings of one module, by index.
pub(crate) struct Live {
    regs: Vec<bool>,
    lets: Vec<bool>,
}

impl Live {
    /// The live registers and bindings of `module`.
    pub(crate) fn of(module: &Module) -> Live {
        let mut live = Live {
            regs: vec![false; module.regs().len()],
            lets: vec![false; module.lets().len()],
        };
        let mut work: Vec<&Expr> = Vec::new();
        work.extend(module.assigns());
        for inst in module.insts() {
            work.extend(&inst.inputs);
        }
        for mem in module.mems() {
            for write in &mem.writes {
                work.extend([&write.addr, &write.data, &write.en]);
            }
        }
        for (index, reg) in module.regs().iter().enumerate() {
            let reads = has_read(&reg.next)
                || reg
                    .reset
                    .as_ref()
                    .is_some_and(|(signal, value)| has_read(signal) || has_read(value));
            if reads {
                live.mark_reg(module, index, &mut work);
            }
        }
        for (index, decl) in module.lets().iter().enumerate() {
            if has_read(&decl.expr) {
                live.mark_let(module, index, &mut work);
            }
        }
        while let Some(expr) = work.pop() {
            match expr {
                Expr::Reg(r) => live.mark_reg(module, r.index(), &mut work),
                Expr::Let(l) => live.mark_let(module, l.index(), &mut work),
                Expr::Input(_) | Expr::Output(_) | Expr::InstOut(..) | Expr::Const(_) => {}
                Expr::Un(_, a)
                | Expr::Extract(a, ..)
                | Expr::Replicate(a, _)
                | Expr::Read(_, a) => {
                    work.push(a);
                }
                Expr::Bin(_, a, b) | Expr::Icmp(_, a, b) => work.extend([&**a, &**b]),
                Expr::Mux(c, t, e) => work.extend([&**c, &**t, &**e]),
            }
        }
        live
    }

    /// True if the register of index `index` is live.
    pub(crate) fn reg(&self, index: usize) -> bool {
        self.regs[index]
    }

    /// True if the binding of index `index` is live.
    pub(crate) fn binding(&self, index: usize) -> bool {
        self.lets[index]
    }

    fn mark_reg<'a>(&mut self, module: &'a Module, index: usize, work: &mut Vec<&'a Expr>) {
        if !self.regs[index] {
            self.regs[index] = true;
            let reg = &module.regs()[index];
            work.push(&reg.next);
            if let Some((signal, value)) = &reg.reset {
                work.extend([signal, value]);
            }
        }
    }

    fn mark_let<'a>(&mut self, module: &'a Module, index: usize, work: &mut Vec<&'a Expr>) {
        if !self.lets[index] {
            self.lets[index] = true;
            work.push(&module.lets()[index].expr);
        }
    }
}

/// True if `expr` holds a `read` form, not counting the bindings it names.
fn has_read(expr: &Expr) -> bool {
    match expr {
        Expr::Read(..) => true,
        Expr::Input(_)
        | Expr::Let(_)
        | Expr::Reg(_)
        | Expr::Output(_)
        | Expr::InstOut(..)
        | Expr::Const(_) => false,
        Expr::Un(_, a) | Expr::Extract(a, ..) | Expr::Replicate(a, _) => has_read(a),
        Expr::Bin(_, a, b) | Expr::Icmp(_, a, b) => has_read(a) || has_read(b),
        Expr::Mux(c, t, e) => has_read(c) || has_read(t) || has_read(e),
    }
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use core_ir::check::check;
    use core_ir::text::parse;

    use super::*;

    /// The names of the live registers and bindings of the top module of
    /// `src`, in name order.
    fn live(src: &str) -> Result<(Vec<String>, Vec<String>), Box<dyn Error>> {
        let design = check(&parse(src).map_err(|d| d.to_string())?).map_err(|d| d.to_string())?;
        let module = &design.modules()[design.top().index()];
        let live = Live::of(module);
        let mut regs: Vec<String> = (0..module.regs().len())
            .filter(|&i| live.reg(i))
            .map(|i| module.regs()[i].name.clone())
            .collect();
        let mut lets: Vec<String> = (0..module.lets().len())
            .filter(|&i| live.binding(i))
            .map(|i| module.lets()[i].name.clone())
            .collect();
        regs.sort();
        lets.sort();
        Ok((regs, lets))
    }

    /// A module with the clock `clk`, the inputs `rst`, `en`, and `a`, the
    /// output `q`, and `body`.
    fn top(body: &str) -> String {
        format!(
            "(design top
  (extern sink (input x (bits 4)) (output y (bits 1)) (deps y (x)))
  (module top
    (input clk clock) (input rst (bits 1)) (input en (bits 1)) (input a (bits 4))
    (output q (bits 4))
{body}))"
        )
    }

    #[test]
    fn a_register_that_only_holds_itself_is_dead() -> Result<(), Box<dyn Error>> {
        let src = top("    (reg hold (bits 4) clk (reset sync rst (const 4 0)))
    (next hold (mux en a hold))
    (assign q a)");
        assert_eq!(live(&src)?, (vec![], vec![]));
        Ok(())
    }

    #[test]
    fn a_ring_of_two_registers_is_dead() -> Result<(), Box<dyn Error>> {
        let src = top("    (reg r1 (bits 4) clk) (reg r2 (bits 4) clk)
    (next r1 (mux en r2 r1)) (next r2 (mux en r1 r2))
    (assign q a)");
        assert_eq!(live(&src)?, (vec![], vec![]));
        Ok(())
    }

    #[test]
    fn a_register_that_only_a_dead_register_reads_is_dead() -> Result<(), Box<dyn Error>> {
        let src = top("    (reg src (bits 4) clk) (reg sink (bits 4) clk)
    (let sum (bits 4) (add src a))
    (next src sum) (next sink (mux en src sink))
    (assign q a)");
        assert_eq!(live(&src)?, (vec![], vec![]));
        Ok(())
    }

    #[test]
    fn a_held_register_that_an_output_reads_stays() -> Result<(), Box<dyn Error>> {
        let src = top(
            "    (reg out (bits 4) clk) (reg feed (bits 4) clk) (reg hold (bits 4) clk)
    (let held (bits 4) (mux en a out))
    (next out held) (next feed (mux en a feed)) (next hold (xor hold feed))
    (assign q out)",
        );
        assert_eq!(
            live(&src)?,
            (vec!["out".to_owned()], vec!["held".to_owned()])
        );
        Ok(())
    }

    #[test]
    fn a_register_that_an_instance_or_a_memory_reads_stays() -> Result<(), Box<dyn Error>> {
        let src = top("    (reg to_inst (bits 4) clk) (reg to_mem (bits 4) clk)
    (mem m (bits 4) 2 clk)
    (inst s sink (x to_inst))
    (write m 0 (const 1 0) to_mem en)
    (next to_inst (mux en a to_inst)) (next to_mem (mux en a to_mem))
    (assign q a)");
        assert_eq!(
            live(&src)?,
            (vec!["to_inst".to_owned(), "to_mem".to_owned()], vec![])
        );
        Ok(())
    }

    /// A dead register with a `read` form stays, so its memory keeps the read
    /// port of the Lean reference lowering.
    #[test]
    fn a_register_with_a_memory_read_stays() -> Result<(), Box<dyn Error>> {
        let src = top("    (reg r (bits 4) clk) (reg s (bits 4) clk)
    (mem m (bits 4) 2 clk)
    (next r (read m (const 1 0))) (next s r)
    (assign q a)");
        assert_eq!(live(&src)?, (vec!["r".to_owned()], vec![]));
        Ok(())
    }
}
