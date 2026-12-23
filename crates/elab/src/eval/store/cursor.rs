// SPDX-License-Identifier: Apache-2.0
//! The cursors of the reads that wait at a part of an aggregate root, and the decision of
//! their holds.

use super::Store;
use crate::agg::Agg;
use crate::hw::{Ref, Root, Val};

/// The part of an aggregate root that a read waits at, with the root not held yet. The cursor
/// follows the steps of the read, so one path names the part.
pub(super) struct Cursor {
    pub(super) part: Ref,
    /// The length of the path of the parked reference. The trail of the steps follows it.
    pub(super) base: usize,
    /// The numbers of the steps of the read from the parked reference, while each step had one.
    /// A step with no number ends the trail (`exact`). The read ends at the part with the path of
    /// the reference followed by the trail.
    pub(super) trail: Vec<usize>,
    pub(super) exact: bool,
    /// Whether the path still follows the read. A step with no number, or a decided hold, ends
    /// it. A cursor that is not live stays in the table, because the log rebuilds the old value
    /// when a change replaced the part of the read.
    pub(super) live: bool,
}

impl Store {
    /// The read parked at `at` waits at the part `r` of a local. With `live`, the part is in an
    /// aggregate root and a later index with a call may hold the root there. Without it, the
    /// part is in a static local: it decides no hold, since a reference to a part of a static
    /// local holds it already, but it keeps the trail of its steps.
    pub(in crate::eval) fn cursor(&mut self, at: usize, r: Ref, live: bool) {
        if let Some(slot) = self.cursors.get_mut(at) {
            *slot = Some(Cursor {
                base: r.path.len(),
                part: r,
                trail: Vec::new(),
                exact: true,
                live,
            });
        }
    }

    /// The walk of the read takes the step `k` from the part of the cursor at `at`. A step with no
    /// number ends the cursor, because no static part follows it.
    pub(in crate::eval) fn cursor_step(&mut self, at: usize, k: Option<usize>) {
        let Some(slot) = self.cursors.get_mut(at) else {
            return;
        };
        if let Some(c) = slot.as_mut() {
            match k {
                Some(number) if c.exact => c.trail.push(number),
                _ => c.exact = false,
            }
        }
        match (k, slot.as_mut()) {
            (Some(k), Some(c)) if c.live => c.part.path.push(k),
            (_, Some(c)) => c.live = false,
            _ => {}
        }
    }

    /// An index with a call of the read at `at` evaluates: the first change of the local in that
    /// time decides the hold.
    pub(in crate::eval) fn arm(&mut self, at: usize) {
        if let Some(Some(c)) = self.cursors.get(at)
            && c.live
        {
            let root = c.part.root;
            self.armed.entry(root).or_default().push(at);
        }
    }

    /// The index of the read at `at` finished. A decision that a change made stays made.
    pub(in crate::eval) fn disarm(&mut self, at: usize) {
        let root = match self.cursors.get(at) {
            Some(Some(p)) => p.part.root,
            _ => return,
        };
        if let Some(list) = self.armed.get_mut(&root) {
            if let Some(i) = list.iter().rposition(|&a| a == at) {
                list.remove(i);
            }
            if list.is_empty() {
                self.armed.remove(&root);
            }
        }
    }

    /// Decides the holds of the reads with an index that evaluates now, before a change of the
    /// local at `root`: the part of a cursor that is a static value holds the local, as Lean
    /// reads the part again from the live root. The decision uses the root as the index found
    /// it, so it comes before the first change. It walks the path of the part once, and a
    /// static part holds. A read decides at most once: the index that changes the root ends the
    /// segment of the read, and the result of that segment is a new value, which has no cursor
    /// (`Evaluator::renewed`). Thus the decision walks at most the steps of the read.
    ///
    /// Each method that changes a local calls it first, and a decision made stays made, so the
    /// store decides the holds before the first change whatever the caller did before.
    pub(super) fn decide_holds(&mut self, root: Root) {
        let Some(list) = self.armed.remove(&root) else {
            return;
        };
        for at in list {
            let holds = match self.cursors.get(at) {
                Some(Some(c)) if c.live => self.is_static_part(c),
                _ => false,
            };
            if holds {
                self.hold_parked(at, root);
                if let Some(Some(c)) = self.cursors.get_mut(at) {
                    c.live = false;
                }
            }
        }
    }

    /// Whether the part of the cursor is a static value, or an absent one, in the live root: one
    /// walk down its path. A read ends at its first index that changes the root, so the window of
    /// a read that decides a hold is empty and the live root is the root that the index found. A
    /// part below a reference or a hardware leaf is none: as in Lean, such a part has no root.
    pub(super) fn is_static_part(&self, c: &Cursor) -> bool {
        let a = match self.root(&c.part.root) {
            Val::Agg(a) => a,
            Val::Hw(_) => return false,
            _ => return true,
        };
        let mut cur: &Agg = a;
        for &k in &c.part.path {
            cur = match cur {
                Agg::Array(_, p) | Agg::Tuple(_, p) | Agg::Record(_, p) | Agg::List(_, p) => {
                    self.stepped(1);
                    match p.0.get(k) {
                        Some(x) => x,
                        None => return true,
                    }
                }
                Agg::Static(_) => return true,
                Agg::Hw(_) | Agg::Ref(..) | Agg::Handle(_) => return false,
            };
        }
        matches!(cur, Agg::Static(_))
    }
}
