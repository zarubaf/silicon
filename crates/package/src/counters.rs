// SPDX-License-Identifier: Apache-2.0
//! The counters of the work of pass 0, for the tests. Pass 0 charges no fuel (front-end spec,
//! section 5.4), and section 5.5 makes it linear in the bytes of the map and of the files. Thus
//! a test of this bound counts the work and not the time. The counters cover steps 2 to 5 (the
//! syntax, the entries, the alias tables, and the cycle walk) and the build of the workspace.
//! They do not cover steps 1 and 6, the usage errors of the files that the driver reads, or
//! step 7, the SHA-256 of the bytes of each file. Pass 0 runs on the thread that calls it, so
//! each thread has its own counts and the tests agree under `cargo test`, where they share a
//! process, as under `nextest`.

use std::cell::Cell;

/// The work of pass 0 since the last `reset` of this thread.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Counts {
    /// The characters that the lexer of the map visited.
    pub lexed: u64,
    /// The tokens that the parser read, each with the bytes of its text: a read compares,
    /// checks, or copies the text of its token at most a fixed number of times.
    pub read: u64,
    /// The bytes of the names, versions, and paths that the checks of step 3 scanned, and the
    /// bytes of the extern keys that the workspace copied.
    pub scanned: u64,
    /// The operations on an ordered map: one for each look-up and each insert (section 5.5).
    pub mapped: u64,
    /// The steps of the cycle walk: one for each alias that it follows and each node that it
    /// pops, and one for each start of a walk.
    pub walked: u64,
}

impl Counts {
    /// The work of pass 0: the sum of all counters. The field list has no `..`, so a new
    /// counter does not compile until it joins the sum.
    pub(crate) fn total(&self) -> u64 {
        let Counts {
            lexed,
            read,
            scanned,
            mapped,
            walked,
        } = *self;
        [lexed, read, scanned, mapped, walked]
            .iter()
            .fold(0u64, |a, n| a.saturating_add(*n))
    }
}

/// What a counter counts.
#[derive(Clone, Copy)]
pub(crate) enum Count {
    Lexed,
    Read,
    Scanned,
    Mapped,
    Walked,
}

thread_local! {
    static COUNTS: Cell<Counts> = Cell::new(Counts::default());
}

/// Sets the counts of this thread to zero.
pub(crate) fn reset() {
    COUNTS.with(|c| c.set(Counts::default()));
}

/// Adds `n` to the count `count` of this thread.
pub(crate) fn add(count: Count, n: usize) {
    let n = u64::try_from(n).unwrap_or(u64::MAX);
    COUNTS.with(|cell| {
        let mut c = cell.get();
        let field = match count {
            Count::Lexed => &mut c.lexed,
            Count::Read => &mut c.read,
            Count::Scanned => &mut c.scanned,
            Count::Mapped => &mut c.mapped,
            Count::Walked => &mut c.walked,
        };
        *field = field.saturating_add(n);
        cell.set(c);
    });
}

/// The counts of this thread since its last `reset`.
pub(crate) fn last() -> Counts {
    COUNTS.with(Cell::get)
}
