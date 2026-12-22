// SPDX-License-Identifier: Apache-2.0
//! Helpers that the test suites of the compiler share.

pub mod bins;
pub mod book;
pub mod core;
pub(crate) mod directive;
pub(crate) mod outcome;
pub(crate) mod report;
pub mod source;
pub mod spawn;
pub mod suite;
pub mod texts;

pub use directive::{Expected, Marker, expected_error, steps, top};
pub use outcome::Outcome;
pub use report::{Report, parse_report};
pub use suite::root;
