// SPDX-License-Identifier: Apache-2.0
//! The parts of the evaluator that need no source: the address width of a memory port (section
//! 7.6), and the records of `diagnostic` with the pending records of an early key (#387).

use super::mem::addr_width;
use super::observe::Records;
use super::{Res, fail};
use crate::Code;
use parse::ast::Pos;

#[test]
fn the_address_width_is_the_ceiling_of_the_log_with_a_minimum_of_one() {
    for (depth, width) in [
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 2),
        (5, 3),
        (8, 3),
        (9, 4),
        (1 << 20, 20),
        ((1 << 20) + 1, 21),
        (16_777_215, 24),
        (16_777_216, 24),
    ] {
        assert_eq!(addr_width(depth), width, "{depth}");
    }
}

/// A failed check that drops the records of an early key at `pos`.
fn dropped_at(pos: Pos) -> Records {
    let mut records = Records::default();
    records.push("kept".to_owned());
    records.open();
    let mark = records.mark();
    records.push("early".to_owned());
    let failed: Res<()> = fail(Code::S013, pos, "out of range".to_owned());
    records.close(failed.as_ref().err().map(|e| (mark, e)));
    records
}

/// The walk keeps the records of an inner walk and of the early keys whose steps passed, and it
/// drops those after the failed check. The run ends with that check, so the assertion holds.
#[test]
fn a_failed_check_drops_only_the_pending_records_after_it() {
    let pos = Pos { line: 3, col: 7 };
    let mut records = Records::default();
    records.open();
    records.push("one".to_owned());
    records.open();
    records.push("inner".to_owned());
    records.close(None);
    let mark = records.mark();
    records.push("spin".to_owned());
    let failed: Res<()> = fail(Code::S013, pos, "out of range".to_owned());
    records.close(failed.as_ref().err().map(|e| (mark, e)));
    assert_eq!(records.finish(&failed).unwrap(), ["one", "inner"]);
    let failed: Res<()> = fail(Code::S013, pos, "out of range".to_owned());
    assert_eq!(dropped_at(pos).finish(&failed).unwrap(), ["kept"]);
}

/// The defect of a run that did not end with the check that dropped an early key.
const NOT_ENDED: &str = "a failed check after an early key did not end the run";

/// A run that goes on after the failed check, as after an error that a later rule recovers
/// from, would show the early key. The check at the end of the run gives a defect, in each
/// build profile.
#[test]
fn a_run_that_goes_on_after_a_dropped_record_is_a_defect() {
    let records = dropped_at(Pos { line: 3, col: 7 }).finish(&Ok(()));
    assert_eq!(records, Err(NOT_ENDED.to_owned()));
}

/// A run that ends with another error than the check is also a defect.
#[test]
fn a_run_that_ends_with_another_error_is_a_defect() {
    let other: Res<()> = fail(Code::S015, Pos { line: 4, col: 1 }, "fuel".to_owned());
    let records = dropped_at(Pos { line: 3, col: 7 }).finish(&other);
    assert_eq!(records, Err(NOT_ENDED.to_owned()));
}

/// A walk that is still open at the end of the run would lose its pending records.
#[test]
fn a_walk_that_is_open_at_the_end_is_a_defect() {
    let mut records = Records::default();
    records.open();
    records.push("early".to_owned());
    let defect = "a walk with an early key is still open at the end of the run";
    assert_eq!(records.finish(&Ok(())), Err(defect.to_owned()));
}

/// The public entries give the defect of the run as `Abort::Defect`, not as a source error.
#[test]
fn the_defect_of_a_run_is_an_abort() {
    let stop: Res<()> = Err(super::Stop::Defect(NOT_ENDED.to_owned()));
    assert!(matches!(crate::finish(stop), Err(crate::Abort::Defect(m)) if m == NOT_ENDED));
}

/// A failed check inside an early key that an outer failed check then drops never ran in Lean.
/// The run ends with the outer check, so the assertion holds for it and not for the inner one.
#[test]
fn an_outer_cut_replaces_a_drop_inside_its_early_key() {
    let (inner, outer) = (Pos { line: 9, col: 2 }, Pos { line: 3, col: 7 });
    let mut records = Records::default();
    records.open();
    let mark = records.mark();
    records.push("early".to_owned());
    records.open();
    let inner_mark = records.mark();
    records.push("inner".to_owned());
    let failed: Res<()> = fail(Code::S013, inner, "out of range".to_owned());
    records.close(failed.as_ref().err().map(|e| (inner_mark, e)));
    let failed: Res<()> = fail(Code::S013, outer, "out of range".to_owned());
    records.close(failed.as_ref().err().map(|e| (mark, e)));
    assert!(records.finish(&failed).unwrap().is_empty());
}

/// Once the walk of a drop ended, its records are kept, so a later cut does not replace it.
#[test]
fn a_later_cut_keeps_a_drop_whose_walk_ended() {
    let mut records = dropped_at(Pos { line: 3, col: 7 });
    records.open();
    let mark = records.mark();
    let later: Res<()> = fail(
        Code::S013,
        Pos { line: 5, col: 1 },
        "out of range".to_owned(),
    );
    records.close(later.as_ref().err().map(|e| (mark, e)));
    assert_eq!(records.finish(&later), Err(NOT_ENDED.to_owned()));
}
