// SPDX-License-Identifier: Apache-2.0
//! Two-key content-addressed hashing (`InterfaceHash` and `ProofKey`).
//!
//! All encodings are canonical, length-prefixed, and span-erased so formatting
//! or source-location changes never perturb proof keys.

use std::fmt;

use core_ir::Pred;
use core_ir::ast::{BinOp, Conn, Dir, Expr, Module, Name, Num, Port, Reset, Stmt, Ty, UnOp};
use package::sha256::{hash as sha256_hash, hex as sha256_hex};
use parse::ast::ContractKind;

use crate::opacity::{ContractClause, OpaqueChildInstance};

/// Digest of a module's public contract interface (name, ports, `requires`, `ensures`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InterfaceHash(pub String);

impl InterfaceHash {
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    #[must_use]
    pub fn short(&self) -> &str {
        self.0.get(..12).unwrap_or(&self.0)
    }
}

impl fmt::Display for InterfaceHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Digest of a module's full proof obligation (`InterfaceHash`, RTL, invariants, child interfaces, toolchain).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofKey(pub String);

impl ProofKey {
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    #[must_use]
    pub fn short(&self) -> &str {
        self.0.get(..12).unwrap_or(&self.0)
    }
}

impl fmt::Display for ProofKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

struct Enc(Vec<u8>);

impl Enc {
    fn new(domain: &str) -> Self {
        let mut e = Self(Vec::new());
        e.str(domain);
        e
    }

    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }

    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.0.extend_from_slice(b);
    }

    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }

    fn opt<T: ?Sized>(&mut self, val: Option<&T>, mut f: impl FnMut(&mut Self, &T)) {
        match val {
            None => self.u8(0),
            Some(v) => {
                self.u8(1);
                f(self, v);
            }
        }
    }

    fn list<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.u64(items.len() as u64);
        for item in items {
            f(self, item);
        }
    }

    fn finish(self) -> String {
        sha256_hex(&sha256_hash(&self.0))
    }
}

fn enc_name(e: &mut Enc, n: &Name) {
    e.str(&n.text);
}

fn enc_num(e: &mut Enc, n: Num) {
    e.u32(n.value);
}

fn enc_port(e: &mut Enc, p: &Port) {
    e.u8(match p.dir {
        Dir::Input => 0,
        Dir::Output => 1,
    });
    enc_name(e, &p.name);
    match p.ty {
        Ty::Clock => e.u8(0),
        Ty::Bits(w) => {
            e.u8(1);
            enc_num(e, w);
        }
    }
}

fn enc_reset(e: &mut Enc, r: &Reset) {
    enc_expr(e, &r.signal);
    enc_expr(e, &r.value);
}

fn enc_conn(e: &mut Enc, c: &Conn) {
    enc_name(e, &c.port);
    enc_expr(e, &c.expr);
}

fn enc_unop(op: UnOp) -> u8 {
    match op {
        UnOp::Not => 0,
    }
}

fn enc_binop(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0,
        BinOp::Sub => 1,
        BinOp::Mul => 2,
        BinOp::And => 3,
        BinOp::Or => 4,
        BinOp::Xor => 5,
        BinOp::Shl => 6,
        BinOp::Shru => 7,
        BinOp::Shrs => 8,
        BinOp::Concat => 9,
    }
}

fn enc_pred(p: Pred) -> u8 {
    match p {
        Pred::Eq => 0,
        Pred::Ne => 1,
        Pred::Ult => 2,
        Pred::Ule => 3,
        Pred::Ugt => 4,
        Pred::Uge => 5,
        Pred::Slt => 6,
        Pred::Sle => 7,
        Pred::Sgt => 8,
        Pred::Sge => 9,
    }
}

fn enc_expr(e: &mut Enc, expr: &Expr) {
    match expr {
        Expr::Ref(n) => {
            e.u8(0);
            enc_name(e, n);
        }
        Expr::InstOut { inst, port, .. } => {
            e.u8(1);
            enc_name(e, inst);
            enc_name(e, port);
        }
        Expr::Const { width, value, .. } => {
            e.u8(2);
            enc_num(e, *width);
            e.bytes(&value.to_bytes_le());
        }
        Expr::Unary { op, arg, .. } => {
            e.u8(3);
            e.u8(enc_unop(*op));
            enc_expr(e, arg);
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            e.u8(4);
            e.u8(enc_binop(*op));
            enc_expr(e, lhs);
            enc_expr(e, rhs);
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            e.u8(5);
            e.u8(enc_pred(*pred));
            enc_expr(e, lhs);
            enc_expr(e, rhs);
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            e.u8(6);
            enc_expr(e, cond);
            enc_expr(e, then);
            enc_expr(e, els);
        }
        Expr::Extract { arg, lo, width, .. } => {
            e.u8(7);
            enc_expr(e, arg);
            e.u32(*lo);
            enc_num(e, *width);
        }
        Expr::Replicate { arg, count, .. } => {
            e.u8(8);
            enc_expr(e, arg);
            enc_num(e, *count);
        }
        Expr::Read { mem, addr, .. } => {
            e.u8(9);
            enc_name(e, mem);
            enc_expr(e, addr);
        }
    }
}

fn enc_stmt(e: &mut Enc, stmt: &Stmt) {
    match stmt {
        Stmt::Let {
            name, width, expr, ..
        } => {
            e.u8(0);
            enc_name(e, name);
            enc_num(e, *width);
            enc_expr(e, expr);
        }
        Stmt::Reg {
            name,
            width,
            clk,
            reset,
            ..
        } => {
            e.u8(1);
            enc_name(e, name);
            enc_num(e, *width);
            enc_name(e, clk);
            e.opt(reset.as_ref(), enc_reset);
        }
        Stmt::Next { reg, expr, .. } => {
            e.u8(2);
            enc_name(e, reg);
            enc_expr(e, expr);
        }
        Stmt::Mem {
            name,
            width,
            depth,
            clk,
            ..
        } => {
            e.u8(3);
            enc_name(e, name);
            enc_num(e, *width);
            enc_num(e, *depth);
            enc_name(e, clk);
        }
        Stmt::Write {
            mem,
            port,
            addr,
            data,
            en,
            ..
        } => {
            e.u8(4);
            enc_name(e, mem);
            e.u32(*port);
            enc_expr(e, addr);
            enc_expr(e, data);
            enc_expr(e, en);
        }
        Stmt::Inst {
            name,
            module,
            conns,
            ..
        } => {
            e.u8(5);
            enc_name(e, name);
            enc_name(e, module);
            e.list(conns, enc_conn);
        }
        Stmt::Assign { out, expr, .. } => {
            e.u8(6);
            enc_name(e, out);
            enc_expr(e, expr);
        }
    }
}

fn enc_clause(e: &mut Enc, clause: &ContractClause) {
    e.u8(match clause.kind {
        ContractKind::Requires => 0,
        ContractKind::Ensures => 1,
        ContractKind::Invariant => 2,
    });
    e.list(&clause.lets, enc_stmt);
    enc_expr(e, &clause.expr);
}

/// Computes the `InterfaceHash` from module name, ports, and canonical `requires`/`ensures`.
///
/// Independent of internal RTL statements, registers, invariants, child implementations, and spans.
#[must_use]
pub fn compute_interface_hash(
    module: &Module,
    requires: &[ContractClause],
    ensures: &[ContractClause],
) -> InterfaceHash {
    let mut e = Enc::new("silicon-iface-v1");
    enc_name(&mut e, &module.name);
    e.list(&module.ports, enc_port);
    e.list(requires, enc_clause);
    e.list(ensures, enc_clause);
    InterfaceHash(e.finish())
}

/// Computes the `ProofKey` binding interface, RTL body, invariants, sorted child interface hashes,
/// toolchain identifier, and optional proof script digest.
#[must_use]
pub fn compute_proof_key(
    iface: &InterfaceHash,
    module: &Module,
    invariants: &[ContractClause],
    children: &[OpaqueChildInstance],
    toolchain: &str,
    script_digest: Option<&str>,
) -> ProofKey {
    type ChildEntry<'a> = (&'a str, &'a str, &'a [(String, Vec<String>)]);
    let mut e = Enc::new("silicon-impl-v1");
    e.str(iface.as_str());
    e.list(&module.stmts, enc_stmt);
    e.list(invariants, enc_clause);
    let mut sorted_children: Vec<ChildEntry<'_>> = children
        .iter()
        .map(|c| {
            (
                c.inst_name.as_str(),
                c.view.interface_hash.as_str(),
                c.view.deps.as_slice(),
            )
        })
        .collect();
    sorted_children.sort_by_key(|(inst, hash, _)| (*inst, *hash));
    e.list(&sorted_children, |enc, (inst, hash, deps)| {
        enc.str(inst);
        enc.str(hash);
        enc.list(deps, |enc2, (out, ins)| {
            enc2.str(out);
            enc2.list(ins, |enc3, inp| enc3.str(inp));
        });
    });
    e.str(toolchain);
    e.opt(script_digest, Enc::str);
    ProofKey(e.finish())
}
