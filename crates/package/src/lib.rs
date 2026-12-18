// SPDX-License-Identifier: Apache-2.0
//! The packages of the Silicon front end (section 4.4 of the front-end spec): SHA-256 for the
//! digest names, the dependency map with the checks of pass 0, and the workspace.

mod check;
mod map;
pub mod sha256;

use std::collections::BTreeMap;
use std::fmt;

use syntax::Pos;

pub use check::{Map, check};

/// The code of pass 0 (section 6.1 of the front-end spec).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// A rule of the dependency map is broken.
    S023,
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Code::S023 => "S023",
        })
    }
}

/// An error of pass 0. Its position is in the map, with the file index 0 (section 6.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: Code,
    pub pos: Pos,
    pub message: String,
}

/// The `PackageId` of a package entry (section 7.1), as Lean `Package.Id`: the name, the
/// version, the canonical source identity, and the content digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageId {
    pub name: String,
    pub version: String,
    pub source: String,
    pub digest: String,
}

/// An alias table (section 9.7): an ordered map from an alias to a package index.
pub type Aliases = BTreeMap<String, usize>;

/// A package of a workspace, as Lean `Package.Pkg`: its `PackageId`, the path of its file in the
/// map, its alias table, and the content of its file. The package `i` has the file index `i + 1`.
pub struct Pkg<T> {
    pub id: PackageId,
    pub path: String,
    pub aliases: Aliases,
    pub file: T,
}

/// A workspace (section 9.7 of the front-end spec), as Lean `Package.Workspace`: the root file
/// with its alias table, and the packages in index order. The root has the file index 0. `T` is
/// the content of a file, for example its parse. A command without a dependency map has a
/// workspace with the root only.
pub struct Workspace<T> {
    pub root: T,
    pub aliases: Aliases,
    pub packages: Vec<Pkg<T>>,
}

/// A single file is the workspace of its root, as the Lean coercion gives it.
impl<T> From<T> for Workspace<T> {
    fn from(root: T) -> Workspace<T> {
        Workspace {
            root,
            aliases: Aliases::new(),
            packages: Vec::new(),
        }
    }
}

impl<T> Workspace<T> {
    /// The content of each file in index order: the root, then the packages.
    pub fn files(&self) -> impl Iterator<Item = &T> {
        std::iter::once(&self.root).chain(self.packages.iter().map(|p| &p.file))
    }

    /// The path in the map of the file with the index `file`. The root has no path in the map.
    #[must_use]
    pub fn path(&self, file: usize) -> Option<&str> {
        let package = self.packages.get(file.checked_sub(1)?)?;
        Some(&package.path)
    }

    /// The workspace with a reference to the content of each file.
    #[must_use]
    pub fn borrowed(&self) -> Workspace<&T> {
        Workspace {
            root: &self.root,
            aliases: self.aliases.clone(),
            packages: self
                .packages
                .iter()
                .map(|p| Pkg {
                    id: p.id.clone(),
                    path: p.path.clone(),
                    aliases: p.aliases.clone(),
                    file: &p.file,
                })
                .collect(),
        }
    }

    /// Applies `f` to the file index and the content of each file, in index order, as Lean
    /// `Workspace.mapM` in `Except`. The first error stops the walk.
    ///
    /// # Errors
    /// Returns the first error of `f`.
    pub fn try_map<U, E>(
        self,
        mut f: impl FnMut(usize, T) -> Result<U, E>,
    ) -> Result<Workspace<U>, E> {
        let root = f(0, self.root)?;
        let mut packages = Vec::with_capacity(self.packages.len());
        for p in self.packages {
            let file = f(packages.len() + 1, p.file)?;
            packages.push(Pkg {
                id: p.id,
                path: p.path,
                aliases: p.aliases,
                file,
            });
        }
        Ok(Workspace {
            root,
            aliases: self.aliases,
            packages,
        })
    }
}
