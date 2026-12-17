// SPDX-License-Identifier: Apache-2.0
//! The packages of the Silicon front end (section 4.4 of the front-end spec): SHA-256 for the
//! digest names, and the workspace.

pub mod sha256;

/// A workspace (section 9.7 of the front-end spec) with one file, the root, as Lean
/// `Package.Workspace`. The root has the file index 0. `T` is the content of a file, for
/// example its parse.
pub struct Workspace<T> {
    pub root: T,
}

impl<T> From<T> for Workspace<T> {
    /// The workspace of the root file `root` alone.
    fn from(root: T) -> Workspace<T> {
        Workspace { root }
    }
}
