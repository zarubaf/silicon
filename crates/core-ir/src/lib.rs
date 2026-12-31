// SPDX-License-Identifier: Apache-2.0
//! The Silicon core IR: typed bit-vector values, the AST, the text format,
//! the checker, and the interpreter.

pub mod ast;
pub mod check;
pub mod deps;
pub mod diag;
#[cfg(feature = "gen")]
pub mod r#gen;
pub mod interp;
pub mod prune;
mod scc;
pub mod text;
pub mod typed;
mod value;
pub mod vectors;

pub use value::{Bits, Pred};
