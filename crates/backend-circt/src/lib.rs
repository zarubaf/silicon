// SPDX-License-Identifier: Apache-2.0
//! Lowers the typed core IR to MLIR text in the CIRCT dialects `hw`, `comb`,
//! and `seq` (spec section 7.3), emits the memory models, and exports Verilog
//! through CIRCT.

mod live;
mod lower;
mod mlir;
mod models;
pub mod names;
mod svnames;
mod verilog;

use std::collections::BTreeSet;

use core_ir::typed::{Design, address_width};

use crate::mlir::{Dir, Pin, Ty};
pub use crate::models::memory_model;
use crate::names::Target;
pub use crate::svnames::verilog_names;
use crate::verilog::verilog;
pub use crate::verilog::{FIRTOOL_ARGS, ToolError};

/// The configuration `(D, W, R, P)` of a memory module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MemConfig {
    /// The number of words `D`.
    pub depth: u32,
    /// The data width `W`.
    pub width: u32,
    /// The number of read ports `R`.
    pub reads: usize,
    /// The number of write ports `P`.
    pub writes: usize,
}

impl MemConfig {
    /// The name of the memory module (spec section 3.4).
    #[must_use]
    pub fn module_name(&self) -> String {
        names::memory_module(self)
    }

    /// The ports of the memory module, in the order of spec section 7.3.
    fn pins(&self) -> Vec<Pin> {
        let addr = Ty::Int(address_width(self.depth));
        let data = Ty::Int(self.width);
        let pin = |dir, name: String, ty| Pin { dir, name, ty };
        let mut pins = vec![pin(Dir::In, "clk".to_owned(), Ty::Clock)];
        for n in 0..self.reads {
            pins.push(pin(Dir::In, format!("r{n}_addr"), addr));
            pins.push(pin(Dir::Out, format!("r{n}_data"), data));
        }
        for n in 0..self.writes {
            pins.push(pin(Dir::In, format!("w{n}_addr"), addr));
            pins.push(pin(Dir::In, format!("w{n}_data"), data));
            pins.push(pin(Dir::In, format!("w{n}_en"), Ty::Int(1)));
        }
        pins
    }
}

/// The MLIR text of each module of `design` for `target`, and the memory
/// configurations.
fn modules(design: &Design, target: Target) -> (String, BTreeSet<MemConfig>) {
    let mut text = String::new();
    let mut configs = BTreeSet::new();
    for module in design.modules() {
        let (module, used) = lower::module(design, module, target);
        text.push_str(&module);
        configs.extend(used);
    }
    (text, configs)
}

/// The MLIR text of `design`: one `hw.module` for each module, and one
/// `hw.module.extern` for each extern and each memory configuration.
///
/// `design` comes from the checker. The lowering relies on its invariants:
/// each typed index is in its table.
#[must_use]
pub fn lower(design: &Design) -> String {
    lower_for(design, Target::Mlir)
}

/// The MLIR text of `design` with the names of `target`.
fn lower_for(design: &Design, target: Target) -> String {
    let (mut text, configs) = modules(design, target);
    text.push_str(&lower::externs(design, target));
    for config in configs {
        text.push_str(&mlir::extern_module(&config.module_name(), &config.pins()));
    }
    text
}

/// The Verilog of `design`, which `firtool` exports from its MLIR. Each
/// module, extern, port, instance, and memory keeps its core name: a name
/// that is a keyword of the Verilog standard is an escaped identifier (spec
/// section 7.3). A register has the name `reg$$<name>`.
///
/// # Errors
///
/// `firtool` is not on the `PATH`, or it fails.
pub fn design_verilog(design: &Design) -> Result<String, ToolError> {
    let exported = verilog(&lower_for(design, Target::Verilog))?;
    Ok(names::restore(&exported))
}

/// The Verilog of one memory model for each configuration of `configs`, in
/// one text. A model has no name of a design, so `firtool` exports its MLIR
/// unchanged.
///
/// # Errors
///
/// `firtool` is not on the `PATH`, or it fails.
pub fn models_verilog(configs: &[MemConfig]) -> Result<String, ToolError> {
    let mlir: String = configs.iter().map(memory_model).collect();
    verilog(&mlir)
}

/// The memory configurations of a checked design, sorted, each once.
#[must_use]
pub fn memory_configs(design: &Design) -> Vec<MemConfig> {
    modules(design, Target::Mlir).1.into_iter().collect()
}
