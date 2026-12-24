// SPDX-License-Identifier: Apache-2.0
//! The counters of the work of the walks and the operations, for the tests. A test of the work
//! counts the nodes that a walk visits and the bytes that an operation makes, so it checks the
//! work and not the time. A run counts into the entry of its own number, which a global counter
//! gives, and a test reads the counts of the last run of its thread. Thus the tests agree
//! under `cargo test`, where they share a process, as under `nextest`.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

/// The work of one run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Counts {
    /// The scalars that the charged scans of strings visited.
    pub scanned: u64,
    /// The digits that the conversions of `str` made.
    pub converted: u64,
    /// The nodes that `Value::size` and `Value::depth` visited.
    pub walked: u64,
    /// The bytes that the join of two strings made.
    pub joined: u64,
    /// The bytes of text that the serialization of a static value wrote.
    pub serialized: u64,
    /// The operands that the check of `==` read the function flag of.
    pub flagged: u64,
    /// The parameter types and result types that the function types made.
    pub params: u64,
    /// The windows of places that opened and closed.
    pub windows: u64,
    /// The pairs of values and of types that an equality or a typed use compared. A type pair
    /// compares two ids.
    pub compared: u64,
    /// The pairs of types that the join of two types visited.
    pub visited: u64,
    /// The nodes of an aggregate that a build or a clone visited.
    pub nodes: u64,
    /// The parts that a selection on an aggregate took.
    pub selected: u64,
    /// The parts that the typed use of an aggregate checked and converted.
    pub typed: u64,
    /// The parts that the binding of an aggregate visited, and the leaves that it made lets for.
    pub bound: u64,
    /// The parts that a reference on the path of a place expanded into.
    pub expanded: u64,
    /// The pairs that the walk of a hardware equality or of a hardware `if` charged.
    pub paired: u64,
    /// The parts that a walk over the leaves of a type visited.
    pub leaves: u64,
    /// The nodes that the path arena gained.
    pub paths: u64,
    /// The containers that a walk along a path into a stored value entered.
    pub stepped: u64,
    /// The steps of work of the table of types: its lookups, and the walks of `Value::ty`.
    pub table: u64,
    /// The expression nodes that scans of the AST visited. The pass before the evaluation scans
    /// each node once. An evaluation that scans an expression again counts here too.
    pub ast: u64,
    /// The lookups of the prefix offset of a part in a word, one for each step on a word.
    pub offsets: u64,
    /// The steps of the loop that builds the write chain of a memory: one for each leaf.
    pub chained: u64,
    /// The core nodes of the memory block, apart from the write chain, that the lowering charged.
    pub blocked: u64,
    /// The second calls of a port that recorded their `S018`.
    pub seconds: u64,
    /// The pieces that the walk of the text of a record visited. The walk runs twice for a
    /// record: once to count its bytes and once to write them.
    pub rendered: u64,
    /// The pieces of the walk of the text of a record that are a leaf: a static value, a
    /// hardware leaf, a name, or a type.
    pub rendered_leaves: u64,
    /// The frames that the walk of the text of a record wrote out.
    pub framed: u64,
    /// The records that `diagnostic` appended.
    pub recorded: u64,
    /// The guards that a hardware arm or a structural context entered.
    pub guarded: u64,
    /// The bytes of a name that the walks of `diagnostic` and the reads of a domain copied into
    /// a new string, outside the text of a record, the bytes of the text of an `S018`, and the
    /// bytes that the sort of the port layout compared in two different names.
    pub text_bytes: u64,
    /// The types that a serialization to a sink without the stored length expanded part by
    /// part. A length pass never expands one.
    pub unfolded: u64,
    /// The bytes of the decimal form of the integers that a run formatted.
    pub formatted: u64,
    /// The powers of ten that the exact check of a digit count built.
    pub powered: u64,
    /// The entries that the log of a local gained, and the queries and the entries that a resolution handled.
    pub logged: u64,
    /// The nodes of the values that a clone visited.
    pub cloned: u64,
    /// The units that a copy made beyond the nodes that `cloned` and `nodes` count: the words of
    /// an integer or a bit vector, the bytes of a text, the parts of a type, and the numbers of a
    /// path or a list. Each such copy counts through `copied`, apart from the copies of names
    /// that `text_bytes` counted before.
    pub copied: u64,
    /// The elements that a linear search of a list visited. Each such search counts through
    /// `searched`.
    pub searched: u64,
    /// The recursive size of the values that references copied.
    pub copies: u64,
    /// The word steps of the bit buffer of a static pack, and the parts that the walk of a
    /// hardware pack visited.
    pub packed: u64,
    /// The keys that the coverage check of a `match` inserted into its map and visited in its
    /// pass for the smallest uncovered value.
    pub covered: u64,
    /// The parts that the static unpack of the payload of a binder made.
    pub unpacked: u64,
    /// The parts of the arms that a walk of a hardware `if` or `match` took, one for each arm
    /// and position.
    pub sided: u64,
    /// The 64-bit words of the integers, constants, and hardware nodes that the run made. The
    /// charge sites do not see this work, so the places that make a wide value count it.
    pub words: u64,
    /// The pieces that the walk of the text of a type or a value in a message visited.
    pub texted: u64,
    /// The parts that the read of a container of handles visited, and the types that it made.
    pub read: u64,
    /// The compares of two keys of the table of public names.
    pub publics: u64,
    /// The bytes of a name that a look-up in the table of symbols hashes and compares.
    pub named: u64,
    /// The steps that a `@TypeOf` took along a part, and the nodes of a static tuple whose type
    /// it built.
    pub queried: u64,
    /// The waiting keys of a walk that the check before a key with a call visited.
    pub waited: u64,
    /// The steps that the check before a key with a call decided by the type of their container.
    pub checked: u64,
    /// The fields, the variants, and the payload types that the shape and the build of the
    /// result of a `@typeInfo` visited.
    pub reflected: u64,
    /// The type nodes that a walk into a type visited: the zero value, the length of the text,
    /// the text, and the serialization.
    pub type_nodes: u64,
    /// The compares of two field symbols in the member map of a generated record type.
    pub mapped: u64,
    /// The field pairs that the look-up of a generated record type compared in its bucket.
    pub matched: u64,
    /// The generated record types that the table made, one for each new field list.
    pub generated: u64,
    /// The package prefixes that an elaboration made, one for each package of the workspace.
    pub prefixed: u64,
    /// The lines that the name map wrote, one for each instantiation, and the compares of its
    /// sort.
    pub listed: u64,
    /// The ports and the names of the `deps` field that the checks of an extern visited, and the
    /// ports that its lowering made.
    pub externed: u64,
    /// The parts of the arguments of an attachment that the check of F55 visited (slice 6a).
    pub attached: u64,
    /// The statements that the walks of the generator of the actual module visited, the names
    /// that its search of the modules with state took, the parts of the paths that its
    /// projections wrote, and the steps of the walk of a schema type (slice 6a).
    pub actual: u64,
    /// The expression nodes and the statements that the tag check visited, the steps of its
    /// fixed point, and the compares of its sorts (slice 6b).
    pub tagged: u64,
}

impl Counts {
    /// The work of the run: the sum of all counters. The field list has no `..`, so a new
    /// counter does not compile until it joins the sum. It takes two lines for each counter.
    #[allow(clippy::too_many_lines)]
    pub(crate) fn total(&self) -> u64 {
        let Counts {
            scanned,
            converted,
            walked,
            joined,
            serialized,
            flagged,
            params,
            windows,
            compared,
            visited,
            nodes,
            selected,
            typed,
            bound,
            expanded,
            paired,
            leaves,
            paths,
            stepped,
            table,
            ast,
            offsets,
            chained,
            blocked,
            seconds,
            rendered,
            rendered_leaves,
            framed,
            recorded,
            guarded,
            text_bytes,
            unfolded,
            formatted,
            powered,
            logged,
            cloned,
            copied,
            searched,
            copies,
            packed,
            covered,
            unpacked,
            sided,
            words,
            texted,
            read,
            publics,
            named,
            queried,
            waited,
            checked,
            reflected,
            type_nodes,
            mapped,
            matched,
            generated,
            prefixed,
            listed,
            externed,
            attached,
            actual,
            tagged,
        } = *self;
        [
            scanned,
            converted,
            walked,
            joined,
            serialized,
            flagged,
            params,
            windows,
            compared,
            visited,
            nodes,
            selected,
            typed,
            bound,
            expanded,
            paired,
            leaves,
            paths,
            stepped,
            table,
            ast,
            offsets,
            chained,
            blocked,
            seconds,
            rendered,
            rendered_leaves,
            framed,
            recorded,
            guarded,
            text_bytes,
            unfolded,
            formatted,
            powered,
            logged,
            cloned,
            copied,
            searched,
            copies,
            packed,
            covered,
            unpacked,
            sided,
            words,
            texted,
            read,
            publics,
            named,
            queried,
            waited,
            checked,
            reflected,
            type_nodes,
            mapped,
            matched,
            generated,
            prefixed,
            listed,
            externed,
            attached,
            actual,
            tagged,
        ]
        .iter()
        .fold(0u64, |a, n| a.saturating_add(*n))
    }
}

/// What a counter counts.
#[derive(Clone, Copy)]
pub(crate) enum Count {
    Scanned,
    Converted,
    Walked,
    Joined,
    Serialized,
    Flagged,
    Params,
    Windows,
    Compared,
    Visited,
    Nodes,
    Selected,
    Typed,
    Bound,
    Expanded,
    Paired,
    Leaves,
    Paths,
    Stepped,
    Table,
    Ast,
    Offsets,
    Chained,
    Blocked,
    Seconds,
    Rendered,
    RenderedLeaves,
    Framed,
    Recorded,
    Guarded,
    TextBytes,
    Unfolded,
    Formatted,
    Powered,
    Logged,
    Cloned,
    Copied,
    Searched,
    Copies,
    Packed,
    Covered,
    Unpacked,
    Sided,
    Words,
    Texted,
    Read,
    Publics,
    Named,
    Queried,
    Waited,
    Checked,
    Reflected,
    TypeNodes,
    Mapped,
    Matched,
    Generated,
    Prefixed,
    Listed,
    Externed,
    Attached,
    Actual,
    Tagged,
}

static COUNTS: Mutex<BTreeMap<u64, Counts>> = Mutex::new(BTreeMap::new());

/// The number of the next run.
static NEXT: AtomicU64 = AtomicU64::new(0);

thread_local! {
    /// The number of the run that this thread works for.
    static RUN: Cell<Option<u64>> = const { Cell::new(None) };
}

/// Starts the counts of a new run on this thread and gives its number. A thread that the run
/// starts later joins with `join`.
pub(crate) fn begin() -> u64 {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    if let Ok(mut counts) = COUNTS.lock() {
        counts.insert(id, Counts::default());
    }
    join(id);
    id
}

/// Makes this thread count into the run `id`.
pub(crate) fn join(id: u64) {
    RUN.with(|run| run.set(Some(id)));
}

/// The number of the run that this thread counts into. A thread that works for the run later,
/// such as the lowering thread, joins it with `join`.
pub(crate) fn current() -> Option<u64> {
    RUN.with(Cell::get)
}

/// The result of `f`, whose work counts nowhere: a check of a debug build that is no work of
/// the run.
pub(crate) fn uncounted<T>(f: impl FnOnce() -> T) -> T {
    let run = RUN.with(|run| run.replace(None));
    let r = f();
    RUN.with(|cell| cell.set(run));
    r
}

/// Adds `n` to the count of the run of this thread. Work outside a run counts nowhere.
pub(crate) fn add(count: Count, n: u64) {
    let Some(id) = RUN.with(Cell::get) else {
        return;
    };
    if let Ok(mut counts) = COUNTS.lock()
        && let Some(c) = counts.get_mut(&id)
    {
        let field = match count {
            Count::Scanned => &mut c.scanned,
            Count::Converted => &mut c.converted,
            Count::Walked => &mut c.walked,
            Count::Joined => &mut c.joined,
            Count::Serialized => &mut c.serialized,
            Count::Flagged => &mut c.flagged,
            Count::Params => &mut c.params,
            Count::Windows => &mut c.windows,
            Count::Compared => &mut c.compared,
            Count::Visited => &mut c.visited,
            Count::Nodes => &mut c.nodes,
            Count::Selected => &mut c.selected,
            Count::Typed => &mut c.typed,
            Count::Bound => &mut c.bound,
            Count::Expanded => &mut c.expanded,
            Count::Paired => &mut c.paired,
            Count::Leaves => &mut c.leaves,
            Count::Paths => &mut c.paths,
            Count::Stepped => &mut c.stepped,
            Count::Table => &mut c.table,
            Count::Ast => &mut c.ast,
            Count::Offsets => &mut c.offsets,
            Count::Chained => &mut c.chained,
            Count::Blocked => &mut c.blocked,
            Count::Seconds => &mut c.seconds,
            Count::Rendered => &mut c.rendered,
            Count::RenderedLeaves => &mut c.rendered_leaves,
            Count::Framed => &mut c.framed,
            Count::Recorded => &mut c.recorded,
            Count::Guarded => &mut c.guarded,
            Count::TextBytes => &mut c.text_bytes,
            Count::Unfolded => &mut c.unfolded,
            Count::Formatted => &mut c.formatted,
            Count::Powered => &mut c.powered,
            Count::Logged => &mut c.logged,
            Count::Cloned => &mut c.cloned,
            Count::Copied => &mut c.copied,
            Count::Searched => &mut c.searched,
            Count::Copies => &mut c.copies,
            Count::Packed => &mut c.packed,
            Count::Covered => &mut c.covered,
            Count::Unpacked => &mut c.unpacked,
            Count::Sided => &mut c.sided,
            Count::Words => &mut c.words,
            Count::Texted => &mut c.texted,
            Count::Read => &mut c.read,
            Count::Publics => &mut c.publics,
            Count::Named => &mut c.named,
            Count::Queried => &mut c.queried,
            Count::Waited => &mut c.waited,
            Count::Checked => &mut c.checked,
            Count::Reflected => &mut c.reflected,
            Count::TypeNodes => &mut c.type_nodes,
            Count::Mapped => &mut c.mapped,
            Count::Matched => &mut c.matched,
            Count::Generated => &mut c.generated,
            Count::Prefixed => &mut c.prefixed,
            Count::Listed => &mut c.listed,
            Count::Externed => &mut c.externed,
            Count::Attached => &mut c.attached,
            Count::Actual => &mut c.actual,
            Count::Tagged => &mut c.tagged,
        };
        *field += n;
    }
}

/// Counts a copy of `n` units that no node count sees (`Counts::copied`). Every such copy counts
/// here, so one measure covers each copy path.
pub(crate) fn copied(n: u64) {
    add(Count::Copied, n);
}

/// Counts a linear search over `n` elements of a list (`Counts::searched`).
pub(crate) fn searched(n: u64) {
    add(Count::Searched, n);
}

/// The counts of the last run of this thread.
pub(crate) fn last() -> Counts {
    last_run().unwrap_or_default()
}

/// The counts of the last run of this thread, or `None` when this thread started no run. A
/// test that needs the run to exist reads the counts with this function.
pub(crate) fn last_run() -> Option<Counts> {
    let id = current()?;
    COUNTS
        .lock()
        .ok()
        .and_then(|counts| counts.get(&id).copied())
}

/// Where a thread that the run of an evaluator starts leaves the number of its run for the
/// thread that waits for it.
pub(crate) type Handoff = Mutex<Option<u64>>;

/// Leaves the number of the run of this thread in `slot`. The thread that started the run
/// calls this at its end.
pub(crate) fn report(slot: &Handoff) {
    if let Ok(mut slot) = slot.lock() {
        *slot = current();
    }
}

/// Makes this thread count into the run that `slot` holds, when a run started.
pub(crate) fn adopt(slot: &Handoff) {
    if let Ok(slot) = slot.lock()
        && let Some(id) = *slot
    {
        join(id);
    }
}
