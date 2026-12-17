// SPDX-License-Identifier: Apache-2.0
//! The source position (sections 6.2 and 9.7 of the front-end spec).

/// A position is a file index, a line, and a column. The root file has the index 0, and the
/// package `i` has the index `i + 1`. The line and the column start at 1. A column counts
/// characters. The fields come in position order: the file, then the line, then the column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pos {
    pub file: usize,
    pub line: usize,
    pub col: usize,
}

impl Pos {
    /// The position at `line` and `col` in the root file.
    #[must_use]
    pub const fn root(line: usize, col: usize) -> Pos {
        Pos { file: 0, line, col }
    }
}
