// SPDX-License-Identifier: Apache-2.0
//! The history of a local that a read waits at. A read that waits at a part of a local while an
//! index evaluates sees the local as it was before that index (Lean keeps the old value in its
//! result). Each change of the local while a read waits appends one entry here, instead of
//! copying the parts that the waiting reads cover:
//!
//! - `Push` and `Pop` change a list part at its end. A `Pop` keeps the element that left.
//! - `Replace` writes a part of a static local. It keeps the part that left.
//! - `Write` is a place update of an aggregate root, or of a static root that takes a hardware
//!   leaf (`Evaluator::rebind`). It changes the live root in place, and it keeps the part that
//!   left with the old forms of the nodes on its path (`Undo`).
//! - `Rebind` binds the whole local again, for an assignment to the local. It keeps the local that
//!   left.
//!
//! The entries of one local are in the order of the changes. The reads that wait at the local
//! nest, so the window of a read is the entries from its mark.
//!
//! The entries have an index by path: a trie with one node for each path that a change named
//! and for each prefix of it. Each node lists the entries at or below its path, the `Replace`
//! and `Rebind` entries at the path itself, and the `Pop` entries of the list at the path by the
//! length that the list had. Thus the window of a read at a path is a binary search at one node,
//! and a read handles only the entries that reach its part.
//!
//! A read resolves its result once, when it knows its last step (`Store::old_part`). The old
//! part is the part as it was at the mark of the read. It starts from the earliest entry in the
//! window that replaced the part or a part above it (`Replace`, `Write`, `Rebind`, or the first
//! `Pop` of a list above that took out the element of the path), else from the live part. Then it
//! undoes the entries at or below the path that came before that start, newest first. A part
//! that no entry reaches stays a reference.
//!
//! The steps of a read walk the local as it was at the mark (`Evaluator::follow_old`), and they
//! never walk a live part that a change replaced. At each path the log tells where the old part
//! is (`Store::old_source`): whole in the live local, whole in the entry of its start, or nowhere
//! whole, because a change reached a part below it. A change below a part keeps its kind and its
//! parts, and only a `push` or a `pop` of the part changes its length. So a step from a changed
//! part checks its number on the part where it lies now, with the old length of a list from the
//! log (`Store::old_len`). A part that lies whole somewhere takes its later steps there, and a
//! view shows a saved part in place of the local. The read copies only the part where it ends.
//! A step that the form of a changed part does not pass copies that part once, and the walk of
//! the copy gives its error. A key that pays for its name at its step copies it too, as a read of
//! the live local resolves its part before that step.
//!
//! Every walk keeps to the path of a place, and no walk recurses over the depth of a value.

use super::Store;
use crate::agg::{Agg, Undo};
use crate::eval::Out;
use crate::hw::{Root, Seen, Val};
use crate::value::{Value, copy_list};
use std::collections::BTreeMap;

/// A change of a local.
enum Change {
    /// A `push`, and the length that the list had before.
    Push { len: usize },
    /// A `pop`: the element that left, and the length that the list had before.
    Pop { saved: Val, len: usize },
    /// A write into the part of a static local: the static part that left.
    Replace(Val),
    /// A place update in place: the part that left and the old forms of its path.
    Write(Undo),
    /// A write that binds the local again: the local that left.
    Rebind(Val),
}

/// A change of the part at `keys`.
struct Edit {
    keys: Vec<usize>,
    change: Change,
    /// The size and the depth of each aggregate node on the path before a `Push` or a `Pop`,
    /// from the root, so that a copy gets the stored numbers of its nodes back.
    stats: Vec<(u64, u64)>,
}

impl Edit {
    /// A `push` into the list at `keys`, which had `len` elements.
    fn push(keys: Vec<usize>, len: usize, stats: Vec<(u64, u64)>) -> Edit {
        Edit {
            keys,
            change: Change::Push { len },
            stats,
        }
    }

    /// A `pop` of the list at `keys`, which had `len` elements.
    fn pop(keys: Vec<usize>, saved: Val, len: usize, stats: Vec<(u64, u64)>) -> Edit {
        Edit {
            keys,
            change: Change::Pop { saved, len },
            stats,
        }
    }

    /// A write that replaced the part of a static local at `keys`.
    fn replace(keys: Vec<usize>, old: Value) -> Edit {
        Edit {
            keys,
            change: Change::Replace(Val::Static(old)),
            stats: Vec::new(),
        }
    }

    /// A place update at `keys`, with the old forms of its path.
    fn write(keys: Vec<usize>, undo: Undo) -> Edit {
        Edit {
            keys,
            change: Change::Write(undo),
            stats: Vec::new(),
        }
    }

    /// A write that bound the whole local again.
    fn rebind(old: Val) -> Edit {
        Edit {
            keys: Vec::new(),
            change: Change::Rebind(old),
            stats: Vec::new(),
        }
    }
}

/// A node of the index by path.
#[derive(Default)]
struct Node {
    children: BTreeMap<usize, usize>,
    /// The entries whose path starts with the path of the node, in the order of the changes.
    below: Vec<usize>,
    /// The `Write` entries among them.
    writes: Vec<usize>,
    /// The entries whose path is the path of the node.
    here: Vec<usize>,
    /// The `Replace`, `Write`, and `Rebind` entries at the path of the node.
    own: Vec<usize>,
    /// The `Pop` entries of the list at the path of the node, by the length of the list before.
    pops: BTreeMap<usize, Vec<usize>>,
}

/// The entry that a part resolves from, and the number of steps of the path that it consumed.
#[derive(Clone, Copy)]
pub(in crate::eval) struct Start {
    pub(in crate::eval) pos: usize,
    pub(in crate::eval) used: usize,
}

/// The first position of `list` from `mark` on, if there is one.
fn first_from(list: &[usize], mark: usize) -> Option<usize> {
    list.get(list.partition_point(|&p| p < mark)).copied()
}

/// The entries of a local, their index by path, and the number of reads that wait at the local.
pub(super) struct History {
    entries: Vec<Edit>,
    /// The index by path. The node 0 is the root.
    nodes: Vec<Node>,
    open: usize,
    /// The last old part that a read resolved, for each path. Reads of one part replay each entry
    /// of the log once, if they resolve the latest mark first. There is one memo for each path
    /// that a read resolved, so the reads of other parts do not evict it. An appended entry
    /// clears them, and they go with the log when the last read resumes.
    memo: BTreeMap<Vec<usize>, Memo>,
}

/// An old part that a read resolved: the mark position, the entry that started the part, and
/// the part. A read with an earlier mark continues from it.
struct Memo {
    at: usize,
    from: Option<usize>,
    part: Val,
}

impl History {
    fn new() -> History {
        History {
            entries: Vec::new(),
            nodes: vec![Node::default()],
            open: 0,
            memo: BTreeMap::new(),
        }
    }

    /// The node of the path `path`, if a change named it or an extension of it.
    fn node(&self, path: &[usize]) -> Option<&Node> {
        let mut at = 0usize;
        for k in path {
            at = *self.nodes.get(at)?.children.get(k)?;
        }
        self.nodes.get(at)
    }

    /// Appends the entry `e`, and lists it at the node of each prefix of its path.
    fn append(&mut self, e: Edit) {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Logged, 1);
        self.memo.clear();
        let pos = self.entries.len();
        let write = matches!(e.change, Change::Write(_));
        let mut at = 0usize;
        if let Some(node) = self.nodes.get_mut(at) {
            node.below.push(pos);
            if write {
                node.writes.push(pos);
            }
        }
        for &k in &e.keys {
            let known = self.nodes.get(at).and_then(|n| n.children.get(&k)).copied();
            at = if let Some(next) = known {
                next
            } else {
                self.nodes.push(Node::default());
                let next = self.nodes.len() - 1;
                if let Some(node) = self.nodes.get_mut(at) {
                    node.children.insert(k, next);
                }
                next
            };
            if let Some(node) = self.nodes.get_mut(at) {
                node.below.push(pos);
                if write {
                    node.writes.push(pos);
                }
            }
        }
        if let Some(node) = self.nodes.get_mut(at) {
            node.here.push(pos);
            match &e.change {
                Change::Replace(_) | Change::Write(_) | Change::Rebind(_) => node.own.push(pos),
                Change::Pop { len, .. } => node.pops.entry(*len).or_default().push(pos),
                Change::Push { .. } => {}
            }
        }
        self.entries.push(e);
    }

    /// The part that the entry at `pos` took out: the element of a `pop`, the part of a write,
    /// or the local of a `Rebind`. A `push` takes nothing out.
    fn saved(&self, pos: usize) -> Option<&Val> {
        match &self.entries.get(pos)?.change {
            Change::Pop { saved, .. } | Change::Replace(saved) | Change::Rebind(saved) => {
                Some(saved)
            }
            Change::Write(undo) => Some(&undo.old),
            Change::Push { .. } => None,
        }
    }

    /// The positions of the entries from `mark` at or below `path`, in the order of the changes.
    fn window(&self, path: &[usize], mark: usize) -> &[usize] {
        let Some(node) = self.node(path) else {
            return &[];
        };
        node.below
            .get(node.below.partition_point(|&p| p < mark)..)
            .unwrap_or_default()
    }

    /// The old part at the root of the local, for a read with the mark `mark`.
    fn old_root(&self, mark: usize) -> OldAt {
        let start = self
            .nodes
            .first()
            .and_then(|n| first_from(&n.own, mark))
            .map(|pos| Start { pos, used: 0 });
        OldAt {
            node: Some(0),
            start,
            depth: 0,
        }
    }

    /// The old part `k` of the old part `at`. Its start is the earliest of the start of `at`, a
    /// write of the part itself, and the first `pop` of the list `at` that took the part out (the
    /// list had `k + 1` elements). Constant work up to the binary searches at the two nodes.
    fn old_child(&self, at: &OldAt, mark: usize, k: usize) -> OldAt {
        let node = at.node.and_then(|n| self.nodes.get(n));
        let child = node.and_then(|n| n.children.get(&k)).copied();
        let depth = at.depth + 1;
        let pop = node
            .and_then(|n| k.checked_add(1).and_then(|len| n.pops.get(&len)))
            .and_then(|list| first_from(list, mark));
        let own = child
            .and_then(|c| self.nodes.get(c))
            .and_then(|n| first_from(&n.own, mark));
        let mut start = at.start;
        for pos in pop.into_iter().chain(own) {
            if start.is_none_or(|b| pos < b.pos) {
                start = Some(Start { pos, used: depth });
            }
        }
        OldAt {
            node: child,
            start,
            depth,
        }
    }

    /// Where the old part `at` is. It changed when an entry from `mark` on and before its start
    /// is at or below its path: then no stored value holds it whole. The first place update
    /// among those entries keeps the old form of the part, and a reference that the update
    /// expanded is the whole old part. A `push` and a `pop` keep each form, so they never give
    /// that form. An unchanged part lies whole in the entry of its start, or in the live local.
    fn source(&self, at: &OldAt, mark: usize) -> Source {
        let limit = at.start.map_or(usize::MAX, |s| s.pos);
        let node = at.node.and_then(|n| self.nodes.get(n));
        let first = |list: &[usize]| first_from(list, mark).filter(|&pos| pos < limit);
        if node.and_then(|n| first(&n.below)).is_none() {
            return at.start.map_or(Source::Live, Source::Saved);
        }
        let header = node.and_then(|n| first(&n.writes)).filter(|&pos| {
            matches!(
                self.entries.get(pos),
                Some(Edit { change: Change::Write(undo), .. })
                    if matches!(undo.levels.get(at.depth), Some(Agg::Ref(..)))
            )
        });
        header.map_or(Source::Changed, Source::Header)
    }

    /// The length that the list `at` had at `mark`, if a `push` or a `pop` of it came from
    /// `mark` on and before its start: the length before the first of them. Else the list has
    /// the length of the part where its start or the live local holds it.
    fn old_list_len(&self, at: &OldAt, mark: usize) -> Option<usize> {
        let limit = at.start.map_or(usize::MAX, |s| s.pos);
        let node = self.nodes.get(at.node?)?;
        let pos = first_from(&node.here, mark).filter(|&pos| pos < limit)?;
        match self.entries.get(pos)?.change {
            Change::Push { len } | Change::Pop { len, .. } => Some(len),
            _ => None,
        }
    }

    /// The earliest entry from `mark` on that replaced the part at `path` or a part above it:
    /// a `Replace`, `Write`, or `Rebind` at a prefix of the path, or the first `Pop` of a list at
    /// a prefix that took out the element that the path names (its list had one element more
    /// than the number of the step). Later entries at the path act on the new part.
    fn start(&self, path: &[usize], mark: usize) -> Option<Start> {
        let mut best: Option<Start> = None;
        let mut at = Some(0usize);
        for d in 0..=path.len() {
            let Some(node) = at.and_then(|n| self.nodes.get(n)) else {
                break;
            };
            let own = first_from(&node.own, mark).map(|pos| Start { pos, used: d });
            let pop = path
                .get(d)
                .and_then(|k| k.checked_add(1).and_then(|len| node.pops.get(&len)))
                .and_then(|list| first_from(list, mark))
                .map(|pos| Start { pos, used: d + 1 });
            for s in own.into_iter().chain(pop) {
                if best.as_ref().is_none_or(|b| s.pos < b.pos) {
                    best = Some(s);
                }
            }
            at = path.get(d).and_then(|k| node.children.get(k)).copied();
        }
        best
    }
}

/// The state of a local before a change of a list, which the log entry of the change needs
/// (`Store::before_list_edit`). It holds the local, the path, and the length of the list that it
/// was made for, so the log entry cannot name another change. It holds nothing while no read
/// waits at the local.
pub(in crate::eval) struct Before(Option<Pending>);

struct Pending {
    root: Root,
    keys: Vec<usize>,
    len: usize,
    stats: Vec<(u64, u64)>,
}

/// A read that waits at a part of a local: the local, and the length of its log when the read
/// parked. The window of the read is the entries from there on. The log lives while a read
/// waits, so a mark never outlives its log.
#[derive(Clone, Copy)]
pub(in crate::eval) struct Mark {
    pub(in crate::eval) root: Root,
    at: usize,
}

/// The old part at a path of a read: the node of the path in the index, if a change named the
/// path or a path below it, the earliest entry that replaced the part (`History::start`), and the
/// depth of the path. A walk takes it one step at a time (`Store::old_child`).
pub(in crate::eval) struct OldAt {
    node: Option<usize>,
    pub(in crate::eval) start: Option<Start>,
    depth: usize,
}

/// Where the old part at a path is (`Store::old_source`). `Live`: the live local holds it.
/// `Saved`: the entry of its start holds it, below the path of that entry. `Header`: it is the
/// reference that the place update at the position expanded. `Changed`: a change reached a part
/// below it, so no stored value holds it whole, but each part of its form is the old one.
#[derive(Clone, Copy)]
pub(in crate::eval) enum Source {
    Live,
    Saved(Start),
    Header(usize),
    Changed,
}

/// The part that a read walks as it was: the part that the log entry at `pos` took out. While it
/// is set, `Store::root` returns that part in place of the live local, and the walk names its
/// steps from the part. It is the one global mode of the store. It spans one walk of a read
/// (`Evaluator::follow_old`): its indices have evaluated, so no user code runs and no change
/// reaches the local.
#[derive(Clone, Copy)]
pub(super) struct View {
    root: Root,
    pos: usize,
}

/// The size and the depth of each aggregate node of `root` on the path `keys`, from the root. A
/// list node at the end of the path counts too, because a `push` and a `pop` change its numbers.
fn node_stats(root: &Agg, keys: &[usize]) -> Vec<(u64, u64)> {
    let mut stats = Vec::new();
    let mut cur = root;
    for &k in keys {
        let (Agg::Array(n, p) | Agg::Tuple(n, p) | Agg::Record(n, p) | Agg::List(n, p)) = cur
        else {
            return stats;
        };
        stats.push((n.size, n.depth));
        match p.0.get(k) {
            Some(x) => cur = x,
            None => return stats,
        }
    }
    if let Agg::List(n, _) = cur {
        stats.push((n.size, n.depth));
    }
    stats
}

/// The size of the static parts of a saved part, which a test counts as copied.
#[cfg(test)]
fn val_size(v: &Val) -> u64 {
    match v {
        Val::Agg(a) => super::static_size(a),
        Val::Static(v) => v.size(),
        _ => 0,
    }
}

/// The part of the value `v` at the numbers `keys`.
fn value_at<'a>(v: &'a mut Value, keys: &[usize]) -> Option<&'a mut Value> {
    let mut cur = v;
    for &k in keys {
        cur = match cur {
            Value::Array(_, xs)
            | Value::Tuple(_, xs)
            | Value::Record(_, xs)
            | Value::List(_, xs) => xs.get_mut(k)?,
            _ => return None,
        };
    }
    Some(cur)
}

/// Undoes the change `e` in `copy`, a copy of the part of its local at a path of `at` steps that
/// `e` extends: a push drops the last element, a pop puts its element back, a write puts its
/// part back, and each node of the copy on the path gets the numbers that it had before the
/// change.
fn undo_in(copy: &mut Val, at: usize, e: &Edit) {
    if let Change::Write(undo) = &e.change {
        undo_write(copy, at, &e.keys, undo);
        return;
    }
    let rel = e.keys.get(at..).unwrap_or_default();
    let apply = |part: &mut Value| match (&e.change, part) {
        (Change::Push { .. }, Value::List(_, ys)) => {
            ys.pop();
        }
        (
            Change::Pop {
                saved: Val::Static(saved),
                ..
            },
            Value::List(_, ys),
        ) => ys.push(saved.clone()),
        (Change::Replace(Val::Static(saved)), part) => *part = saved.clone(),
        _ => {}
    };
    match copy {
        Val::Static(value) => {
            if let Some(part) = value_at(value, rel) {
                apply(part);
            }
        }
        Val::Agg(root) => {
            let mut cur: &mut Agg = root;
            for (i, &k) in rel.iter().enumerate() {
                match cur {
                    Agg::Array(node, parts)
                    | Agg::Tuple(node, parts)
                    | Agg::Record(node, parts)
                    | Agg::List(node, parts) => {
                        if let Some(&(size, depth)) = e.stats.get(at + i) {
                            node.size = size;
                            node.depth = depth;
                        }
                        let Some(part) = parts.0.get_mut(k) else {
                            return;
                        };
                        cur = part;
                    }
                    Agg::Static(value) => {
                        if let Some(part) = value_at(value, rel.get(i..).unwrap_or_default()) {
                            apply(part);
                        }
                        return;
                    }
                    _ => return,
                }
            }
            match cur {
                Agg::Static(value) => apply(value),
                Agg::List(node, parts) => {
                    if let Some(&(size, depth)) = e.stats.get(at + rel.len()) {
                        node.size = size;
                        node.depth = depth;
                    }
                    match &e.change {
                        Change::Push { .. } => {
                            parts.0.pop();
                        }
                        Change::Pop { saved, .. } => {
                            if let Ok(saved) = Agg::of_val(saved.clone()) {
                                parts.0.push(saved);
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

/// Undoes the place update `undo` at `keys` in `copy`, a copy of the part at a path of `at`
/// steps that `keys` extends. Each level of the path below the copy gets its old form back: a
/// node its old numbers and its kind, a static container its value, and an expanded reference the
/// reference itself. The part that left goes back at the end. The work is the number of levels
/// plus the parts of each level that changes its form and the size of the part that left, which
/// the charge of the update paid for once. A level that keeps its form moves its parts, with no
/// copy.
fn undo_write(copy: &mut Val, at: usize, keys: &[usize], undo: &Undo) {
    let mut cur = match Agg::of_val(std::mem::replace(copy, Val::Static(Value::Unit))) {
        Ok(a) => a,
        Err(v) => {
            *copy = v;
            return;
        }
    };
    let mut stack: Vec<(&Agg, Vec<Agg>, usize)> = Vec::new();
    let mut d = at;
    let bottom = loop {
        let Some(form) = undo.levels.get(d) else {
            if undo.levels.len() == keys.len() {
                break Agg::of_val(undo.old.clone()).unwrap_or(Agg::Static(Value::Unit));
            }
            // The rest of the path lies inside a static value, which takes its old part back.
            if let (Agg::Static(v), Val::Static(w)) = (&mut cur, &undo.old)
                && let Some(part) = value_at(v, keys.get(d..).unwrap_or_default())
            {
                *part = w.clone();
            }
            break cur;
        };
        if let Agg::Ref(..) = form {
            break form.clone();
        }
        let mut parts = match cur {
            Agg::Array(_, mut p)
            | Agg::Tuple(_, mut p)
            | Agg::Record(_, mut p)
            | Agg::List(_, mut p) => std::mem::take(&mut p.0),
            Agg::Static(mut v) => match &mut v {
                Value::Array(_, xs)
                | Value::Tuple(_, xs)
                | Value::Record(_, xs)
                | Value::List(_, xs) => std::mem::take(xs).into_iter().map(Agg::Static).collect(),
                _ => break Agg::Static(v),
            },
            other => break other,
        };
        let Some(k) = keys.get(d).copied() else {
            break Agg::Static(Value::Unit);
        };
        let Some(child) = parts
            .get_mut(k)
            .map(|x| std::mem::replace(x, Agg::Static(Value::Unit)))
        else {
            break Agg::Static(Value::Unit);
        };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Stepped, 1);
        stack.push((form, parts, k));
        cur = child;
        d += 1;
    };
    let mut cur = bottom;
    while let Some((form, mut parts, k)) = stack.pop() {
        if let Some(slot) = parts.get_mut(k) {
            *slot = cur;
        }
        cur = match form {
            Agg::Static(v) => {
                let mut v = v.clone();
                if let Value::Array(_, xs)
                | Value::Tuple(_, xs)
                | Value::Record(_, xs)
                | Value::List(_, xs) = &mut v
                {
                    *xs = parts
                        .into_iter()
                        .filter_map(|x| match x {
                            Agg::Static(w) => Some(w),
                            _ => None,
                        })
                        .collect();
                }
                Agg::Static(v)
            }
            node => node.with(parts),
        };
    }
    *copy = cur.into_val();
}

impl Store {
    /// A read parks at the local: the mark of its window.
    pub(super) fn open_log(&mut self, root: Root) -> Mark {
        let log = self.history.entry(root).or_insert_with(History::new);
        log.open += 1;
        Mark {
            root,
            at: log.entries.len(),
        }
    }

    /// A read at the local resumed. The last one clears the log.
    pub(super) fn close_log(&mut self, root: Root) {
        if let Some(log) = self.history.get_mut(&root) {
            log.open = log.open.saturating_sub(1);
            if log.open == 0 {
                self.history.remove(&root);
            }
        }
    }

    /// The number of entries in the log of the local.
    fn logged(&self, root: Root) -> usize {
        self.history.get(&root).map_or(0, |log| log.entries.len())
    }

    /// The numbers of the nodes on the path `keys`, if a read waits at the local and so a change
    /// must go to the log. They come before the change.
    fn stats_before(&self, root: Root, keys: &[usize]) -> Option<Vec<(u64, u64)>> {
        self.history.get(&root)?;
        Some(match self.root(&root) {
            Val::Agg(a) => node_stats(a, keys),
            _ => Vec::new(),
        })
    }

    /// Whether a read waits at the local, so that a change goes to the log.
    fn is_logged(&self, root: Root) -> bool {
        self.history.contains_key(&root)
    }

    /// Appends the change `e` to the log of the local.
    fn log_edit(&mut self, root: Root, e: Edit) {
        if let Some(log) = self.history.get_mut(&root) {
            log.append(e);
        }
    }

    /// The state of the local at `root` before a `push` or a `pop` along `keys` of a list that
    /// has `len` elements. It comes before the change. The change then goes through
    /// `push_static` or `take_agg` with `put_back` (`pop_static` for a `pop`), and the caller
    /// logs it with `log_push` or `log_pop` on this token.
    pub(in crate::eval) fn before_list_edit(
        &self,
        root: Root,
        keys: &[usize],
        len: usize,
    ) -> Before {
        Before(self.stats_before(root, keys).map(|stats| Pending {
            root,
            keys: copy_list(keys),
            len,
            stats,
        }))
    }

    /// Logs the `push` that `before` was made for, if a read waits at the local.
    pub(in crate::eval) fn log_push(&mut self, before: Before) {
        if let Some(p) = before.0 {
            self.log_edit(p.root, Edit::push(p.keys, p.len, p.stats));
        }
    }

    /// Logs the `pop` of `saved` that `before` was made for, if a read waits at the local.
    pub(in crate::eval) fn log_pop(&mut self, before: Before, saved: &Agg) {
        if let Some(p) = before.0 {
            self.log_edit(
                p.root,
                Edit::pop(p.keys, saved.clone().into_val(), p.len, p.stats),
            );
        }
    }

    /// Writes `w` over the part of the static local at `keys`, and logs the part that left if a
    /// read waits at the local.
    pub(in crate::eval) fn replace_part(&mut self, root: Root, keys: &[usize], w: Value) {
        self.decide_holds(root);
        if let Some(part) = self.part_mut(root, keys) {
            let old = std::mem::replace(part, w);
            if self.is_logged(root) {
                self.log_edit(root, Edit::replace(copy_list(keys), old));
            }
        }
    }

    /// Binds the local at `root` again to `y`, and logs the value that left if a read waits at
    /// the local.
    pub(in crate::eval) fn rebind_local(&mut self, root: Root, y: Val) {
        self.decide_holds(root);
        if let Root::Local(frame, id) = root
            && let Some(slot) = self.frames.get_mut(frame).and_then(|f| f.get_mut(&id))
        {
            let old = std::mem::replace(&mut slot.value, y);
            self.log_edit(root, Edit::rebind(old));
        }
    }

    /// Takes the local at `root` out of its slot for a place update, with no copy. The caller
    /// gives the new local back with `put_written`.
    pub(in crate::eval) fn take_for_write(&mut self, root: Root) -> Val {
        self.decide_holds(root);
        self.take_root(&root)
    }

    /// Puts the local `v` back after a place update at `keys`. If a read waits at the local, the
    /// log keeps the part that left and the old forms of the path (`undo`), so a read that the
    /// update reached gets its old part back from the live local. Thus the update copies no part
    /// of the root, and its work stays in the work of its path.
    pub(in crate::eval) fn put_written(&mut self, root: Root, keys: &[usize], v: Val, undo: Undo) {
        self.put_back(root, v);
        if self.is_logged(root) {
            self.log_edit(root, Edit::write(copy_list(keys), undo));
        }
    }

    /// Whether the log has entries from the mark on.
    fn changed_since(&self, mark: Mark) -> bool {
        self.logged(mark.root) > mark.at
    }

    /// Takes the read parked at `at` back, with its mark if the read walks its steps in the old
    /// local (`Evaluator::follow_old`): the read refers to a part of the local, and the log has
    /// entries in its window. A result of another kind resolves now. The window of a read with a
    /// mark stays open until `finish`, so the walk reads the log.
    pub(in crate::eval) fn unpark(&mut self, at: usize) -> (Out, Option<Mark>) {
        if let Some(slot) = self.cursors.get_mut(at) {
            *slot = None;
        }
        let (outs, marks) = self.release(at);
        let out = outs
            .into_iter()
            .next()
            .unwrap_or(Out::Made(Val::Static(crate::value::Value::Unit)));
        let mut marks = marks.into_iter();
        let mark = marks.next().flatten();
        for later in marks.flatten() {
            self.close_log(later.root);
        }
        let Some(mark) = mark else {
            return (out, None);
        };
        if self.changed_since(mark) && matches!(&out, Out::Ref(r) if r.root == mark.root) {
            return (out, Some(mark));
        }
        let out = self.resolved(out, mark);
        self.close_log(mark.root);
        (out, None)
    }

    /// The read resolved: its window and its view are not needed any more.
    pub(in crate::eval) fn finish(&mut self, mark: &Mark) {
        self.view = None;
        self.close_log(mark.root);
    }

    /// The old local, or the old part, that the walk of a read finds in place of the live `root`,
    /// if a view is set for it.
    pub(super) fn viewed(&self, root: &Root) -> Option<&Val> {
        let view = self.view.as_ref()?;
        if view.root != *root {
            return None;
        }
        self.history.get(root)?.saved(view.pos)
    }

    /// The old part at `path`, for the read at `mark`: one walk down the index.
    pub(in crate::eval) fn old_at(&self, mark: Mark, path: &[usize]) -> OldAt {
        let Some(log) = self.history.get(&mark.root) else {
            return OldAt {
                node: None,
                start: None,
                depth: path.len(),
            };
        };
        let mut at = log.old_root(mark.at);
        for &k in path {
            at = log.old_child(&at, mark.at, k);
        }
        at
    }

    /// The old part `k` of the old part `at`, for the read at `mark`.
    pub(in crate::eval) fn old_child(&self, mark: Mark, at: &OldAt, k: usize) -> OldAt {
        match self.history.get(&mark.root) {
            Some(log) => log.old_child(at, mark.at, k),
            None => OldAt {
                node: None,
                start: None,
                depth: at.depth + 1,
            },
        }
    }

    /// Where the old part `at` of the read at `mark` is.
    pub(in crate::eval) fn old_source(&self, mark: Mark, at: &OldAt) -> Source {
        self.history
            .get(&mark.root)
            .map_or(Source::Live, |log| log.source(at, mark.at))
    }

    /// The form of the changed old part `at` at `path`: the part where its start or the live
    /// local holds it now. Each change below the part kept its kind and its parts, so a step
    /// with a number checks on it as on the old part. Only the length of a list can differ
    /// (`old_len`).
    pub(in crate::eval) fn old_shape(
        &self,
        mark: Mark,
        at: &OldAt,
        path: &[usize],
    ) -> Option<Seen<'_>> {
        match at.start {
            Some(s) => {
                let log = self.history.get(&mark.root)?;
                Some(self.part_of(log.saved(s.pos)?, path.get(s.used..)?))
            }
            None => Some(self.current(mark.root, path)),
        }
    }

    /// The form of the changed old part `child`, the part `k` of the changed old part `at` with
    /// the form `shape`, in constant work. A part with the start of `at` lies at the step `k` of
    /// that form. A part with a start of its own lies whole in the entry of that start.
    pub(in crate::eval) fn old_shape_child<'s>(
        &'s self,
        mark: Mark,
        at: &OldAt,
        child: &OldAt,
        shape: Seen<'s>,
        k: usize,
    ) -> Option<Seen<'s>> {
        match child.start {
            Some(s) if at.start.is_none_or(|p| p.pos != s.pos) => {
                let log = self.history.get(&mark.root)?;
                Some(self.part_of(log.saved(s.pos)?, &[]))
            }
            _ => Some(self.step(shape, k)),
        }
    }

    /// The old length of the changed list `at`, if a `push` or a `pop` changed it.
    pub(in crate::eval) fn old_len(&self, mark: Mark, at: &OldAt) -> Option<usize> {
        self.history.get(&mark.root)?.old_list_len(at, mark.at)
    }

    /// The reference that the place update at `pos` expanded at the depth of `at`: the whole old
    /// part, in constant work.
    pub(in crate::eval) fn old_header(&self, mark: Mark, pos: usize, at: &OldAt) -> Option<Val> {
        match &self.history.get(&mark.root)?.entries.get(pos)?.change {
            Change::Write(undo) => undo.levels.get(at.depth).map(|a| a.clone().into_val()),
            _ => None,
        }
    }

    /// Shows the part that the entry at `pos` took out in place of the local of the read at
    /// `mark`, until `hide` or `finish`.
    pub(in crate::eval) fn show(&mut self, mark: Mark, pos: usize) {
        self.view = Some(View {
            root: mark.root,
            pos,
        });
    }

    /// The live local shows again.
    pub(in crate::eval) fn hide(&mut self) {
        self.view = None;
    }

    /// A copy of the part at `path` as it was at the mark of the read, if a change reached it
    /// (`old_part`).
    pub(in crate::eval) fn old_copy(&mut self, mark: Mark, path: &[usize]) -> Option<Val> {
        self.old_part(mark, path)
    }

    /// The part at `path` of the local, as it was at the mark of a read, if a change in its
    /// window reached it. A part that no change reaches is the same as the live part, so it
    /// needs no copy.
    fn old_part(&mut self, mark: Mark, path: &[usize]) -> Option<Val> {
        let log = self.history.get(&mark.root)?;
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Logged, 1);
        let start = log.start(path, mark.at);
        let from = start.as_ref().map(|s| s.pos);
        let below = log.window(path, mark.at);
        let upto = from.map_or(below.len(), |pos| below.partition_point(|&p| p < pos));
        let undo = below.get(..upto).unwrap_or_default();
        if start.is_none() && undo.is_empty() {
            return None;
        }
        // A read that parked earlier continues the undo of a later read of the same part: the
        // entries from its mark on and before the mark of the later read are left to undo.
        let memo = log
            .memo
            .get(path)
            .filter(|m| m.from == from && mark.at <= m.at);
        let (mut v, undo) = match memo {
            Some(m) => (
                m.part.clone(),
                undo.get(..undo.partition_point(|&p| p < m.at))
                    .unwrap_or_default(),
            ),
            None => (self.old_start(mark, path, start.as_ref())?, undo),
        };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Logged, undo.len() as u64);
        for e in undo.iter().rev().filter_map(|&p| log.entries.get(p)) {
            #[cfg(test)]
            crate::counters::add(
                crate::counters::Count::Copies,
                match &e.change {
                    Change::Push { .. } | Change::Rebind(_) => 0,
                    Change::Pop { saved: w, .. } | Change::Replace(w) => val_size(w),
                    Change::Write(undo) => val_size(&undo.old),
                },
            );
            undo_in(&mut v, path.len(), e);
        }
        // The memo serves another read that waits at the local. Without one, its clone is waste.
        if let Some(log) = self.history.get_mut(&mark.root).filter(|l| l.open > 1) {
            log.memo.insert(
                copy_list(path),
                Memo {
                    at: mark.at,
                    from,
                    part: v.clone(),
                },
            );
        }
        Some(v)
    }

    /// The part at `path` before the undo: the live part, or the part that the entry `start`
    /// took out.
    fn old_start(&self, mark: Mark, path: &[usize], start: Option<&Start>) -> Option<Val> {
        let log = self.history.get(&mark.root)?;
        Some(match start {
            None => Store::own(self.current(mark.root, path)),
            Some(s) => {
                let rel = path.get(s.used..)?;
                Store::own(self.part_of(log.saved(s.pos)?, rel))
            }
        })
    }

    /// The result `out`, as the window of the read at `mark` left the part it refers to: a part
    /// that a change reached becomes a copy of its old value, which still holds the local
    /// (`Out::Kept`), and any other result stays as it is.
    pub(in crate::eval) fn resolved(&mut self, out: Out, mark: Mark) -> Out {
        let Out::Ref(r) = out else {
            return out;
        };
        if r.root != mark.root {
            return Out::Ref(r);
        }
        match self.old_part(mark, &r.path) {
            Some(v) => Out::Kept(v, mark.root),
            None => Out::Ref(r),
        }
    }
}
