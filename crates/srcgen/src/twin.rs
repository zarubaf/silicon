// SPDX-License-Identifier: Apache-2.0
//! The twin of a typed program (front-end spec 11.4): the same program with
//! each comptime construct written out. The oracle runs both programs on
//! the same source vectors and expects the same outputs.
//!
//! The twin walks from the top instantiation with the static env of each
//! frame. Its modules have no parameters and its expressions no static
//! names, so no static computation is left for a front end:
//!
//! - Each reached instantiation becomes a module without parameters, named
//!   after its module and the argument tokens of front-end design 7.1 with
//!   `_` for `$`. A generated name has no `_`, so no twin name collides.
//! - Each static expression folds to a decimal literal.
//! - A `comptime if` becomes a block of its selected branch, and a
//!   `comptime for` one block per iteration.
//! - A name that a loop body declares gets the suffix `_<binder>_<token>`
//!   per iteration, so the twin never depends on how elaboration treats a
//!   declaration that sibling blocks repeat in one frame (spec 7.3).
//! - `const`s, `comptime fn`s, static `let`s, and `static_assert`s go.
//! - A helper that takes or declares resources (its name starts with `H`)
//!   goes too. Each call of it becomes its body, with new names for its
//!   declarations, a typed `let` for each data actual, and the resource
//!   that a handle actual names in the place of the handle formal.
//!
//! A static fault is a builder bug. The twin then keeps the construct as it
//! is, with its static names (`build::STATIC_PREFIXES` and digits).
//! `Twin::static_names` finds them: the tests and `diff-si` check each twin
//! with it, so they show the bug.

use super::build::{BuildFault, STATIC_PREFIXES};
use super::emitted::{ROOT, emitted};
use super::eval::{Env, Fault, Scope, Value, eval, exec_static, leaf_bits, leaves, loop_values};
use super::program::{
    Dom, EnumDef, FTy, FieldTy, FwdPort, HBin, HExpr, Item, Match, PTy, Pattern, Place, Port,
    Ports, Program, Radix, SExpr, STy, Scalar, Stmt, StructDef, Ty, domains_of, helper_of,
    is_resource_helper, module_of, render_items,
};
use super::public::{Public, sort_layout};
use num_bigint::{BigInt, BigUint, Sign};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

/// The source text of a twin and its top selection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Twin {
    pub text: String,
    pub top: String,
    clocked: bool,
    /// The domain formals of a top with two or more domains.
    domains: Vec<String>,
    ports: Vec<TwinPort>,
}

/// A port of the top module of a twin: its public name in the program, its
/// name in the twin, and its leaves after the name in packing order.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TwinPort {
    public: Public,
    name: String,
    output: bool,
    leaves: Vec<(String, Scalar)>,
    /// The annotation of the port in a top with two or more domains.
    domain: Option<String>,
}

/// The suffix of a reset entry, which a vector line lists first.
const RESET: &str = "$0rst";

/// The pairs of the program name and the twin name of some leaves.
type LeafNames = Vec<(String, String)>;

/// A vector line that does not fit the ports of a twin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineError(String);

impl fmt::Display for LineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for LineError {}

impl Twin {
    /// The `in=` line `line` of the program, for the twin: each entry has
    /// the name of its port in the twin, and the entries follow the layout
    /// of the twin, which sorts the scalar ports by the bytes of their
    /// names. The reset entry stays first. A name that the ports do not
    /// have, a name twice, and a missing name are errors.
    ///
    /// # Errors
    ///
    /// Returns the reason if `line` does not list the inputs of the program.
    pub fn input_line(&self, line: &str) -> Result<String, LineError> {
        self.map_line("in", line, false)
    }

    /// The `out=` line `line` of the twin, for the program: each entry has
    /// the public name of its port, and the entries follow the layout of
    /// the program, which sorts by public name and then by numeric key.
    ///
    /// # Errors
    ///
    /// Returns the reason if `line` does not list the outputs of the twin.
    pub fn output_line(&self, line: &str) -> Result<String, LineError> {
        self.map_line("out", line, true)
    }

    /// The pairs of the program name and the twin name of each leaf of the
    /// ports in one direction, in the layout of the twin and in the layout
    /// of the program.
    fn leaf_names(&self, output: bool) -> (LeafNames, LeafNames) {
        let mut ports: Vec<&TwinPort> = self.ports.iter().filter(|p| p.output == output).collect();
        let expand = |ports: &[&TwinPort]| -> LeafNames {
            ports
                .iter()
                .flat_map(|p| {
                    p.leaves.iter().map(|(suffix, _)| {
                        (
                            format!("{}{suffix}", p.public),
                            format!("{}{suffix}", p.name),
                        )
                    })
                })
                .collect()
        };
        ports.sort_by(|a, b| a.name.cmp(&b.name));
        let twin_order = expand(&ports);
        sort_layout(&mut ports, |p| (p.output, &p.public));
        (twin_order, expand(&ports))
    }

    /// `line` with the prefix `kind` (`in` or `out`), mapped between the
    /// names of the program and of the twin. `to_program` selects the
    /// direction: an output line of the twin goes to the program.
    fn map_line(&self, kind: &str, line: &str, to_program: bool) -> Result<String, LineError> {
        let bad = |why: String| LineError(format!("`{line}`: {why}"));
        let (line, event) = line
            .split_once(" ev=")
            .map_or((line, None), |(l, e)| (l, Some(e)));
        let inner = line
            .strip_prefix(kind)
            .and_then(|l| l.strip_prefix("=("))
            .and_then(|l| l.strip_suffix(')'))
            .ok_or_else(|| bad(format!("not a line of the form `{kind}=(...)`")))?;
        let words: Vec<&str> = inner.split_whitespace().collect();
        if !words.len().is_multiple_of(2) {
            return Err(bad("an entry has no value".to_owned()));
        }
        let mut entries: BTreeMap<&str, &str> = BTreeMap::new();
        let mut resets = Vec::new();
        for pair in words.chunks(2) {
            let [name, value] = pair else {
                return Err(bad("an entry has no value".to_owned()));
            };
            if name.ends_with(RESET) && !to_program {
                resets.push(format!("{name} {value}"));
            } else if entries.insert(name, value).is_some() {
                return Err(bad(format!("the name `{name}` occurs twice")));
            }
        }
        let (twin_order, program_order) = self.leaf_names(to_program);
        // Each pair is the name that the line has and the name that it gets,
        // in the layout of the result.
        let pairs: Vec<(&String, &String)> = if to_program {
            program_order.iter().map(|(p, t)| (t, p)).collect()
        } else {
            twin_order.iter().map(|(p, t)| (p, t)).collect()
        };
        let mut out = resets;
        for (have, give) in pairs {
            let Some(value) = entries.remove(have.as_str()) else {
                return Err(bad(format!("the name `{have}` is missing")));
            };
            out.push(format!("{give} {value}"));
        }
        if let Some(name) = entries.keys().next() {
            return Err(bad(format!("the name `{name}` is no port of the twin")));
        }
        let event = event.map_or_else(String::new, |e| format!(" ev={e}"));
        Ok(format!("{kind}=({}){event}", out.join(" ")))
    }

    /// The static names left in the text: identifiers of a static prefix
    /// of the builder and digits (a parameter, const, `comptime fn`,
    /// static `let`, or loop binder). A static fault of the twin leaves
    /// them, so a twin of a built program has none. `x` is also a helper
    /// formal, so it is no static prefix.
    #[must_use]
    pub fn static_names(&self) -> Vec<String> {
        syntax::lex(&self.text, usize::MAX)
            .tokens
            .iter()
            .filter(|t| t.kind == syntax::SyntaxKind::Ident)
            .filter_map(|t| self.text.get(t.range.clone()))
            .filter(|n| {
                let mut cs = n.chars();
                cs.next().is_some_and(|c| STATIC_PREFIXES.contains(c))
                    && !cs.as_str().is_empty()
                    && cs.all(|c| c.is_ascii_digit())
            })
            .map(str::to_owned)
            .collect()
    }
}

/// The name in the twin of the entry `base[key]`; no generated name has an
/// `_`, so it is new.
fn entry_name(base: &str, key: u32) -> String {
    format!("{base}_{key}")
}

/// The twin of `program`.
#[must_use]
pub fn twin(program: &Program) -> Twin {
    // A const that faults leaves an empty scope. Each fold that reads a
    // const or a `comptime fn` then fails, and its static name stays in
    // the twin, where the tests find it; `twin` returns no error.
    let scope = Scope::new(&program.items).unwrap_or_default();
    match walk(&program.items, &program.top, &program.args, scope) {
        Some(w) => Twin {
            text: render_items(&w.items),
            top: w.top,
            clocked: w.clocked,
            domains: w.domains,
            ports: w.ports,
        },
        // A container argument is a fault of the builder; the static names
        // of the program stay, where the tests find them.
        None => Twin {
            text: render_items(&program.items),
            top: program.top(),
            clocked: program.ports.clocked,
            domains: program.ports.domains.clone(),
            ports: Vec::new(),
        },
    }
}

impl Program {
    /// The binding schema that `schema` prints for the top (contracts spec,
    /// section 4): the emitted name, the one domain `clock` of a clocked top
    /// with its reset, and each port in the port layout, also an empty one.
    ///
    /// # Errors
    ///
    /// A port with a shape that the builder does not make is a fault of the
    /// builder.
    pub fn schema(&self) -> Result<String, BuildFault> {
        let twin = twin(self);
        let mut domains = twin.domains.clone();
        if domains.is_empty() && twin.clocked {
            domains.push("clock".to_owned());
        }
        let quoted = domains
            .iter()
            .map(|d| format!(" \"{d}\""))
            .collect::<Vec<_>>()
            .concat();
        let events = if domains.len() > 1 {
            quoted.as_str()
        } else {
            ""
        };
        let reset = (domains.iter())
            .map(|d| format!("\n    (reset \"{d}\")"))
            .collect::<Vec<_>>()
            .concat();
        let place = |p: &TwinPort| match (&p.domain, domains.first()) {
            (Some(d), _) | (None, Some(d)) => format!("(in \"{d}\")"),
            (None, None) => "(comb)".to_owned(),
        };
        let side = |output: bool| -> Result<String, BuildFault> {
            let mut ports: Vec<&TwinPort> =
                twin.ports.iter().filter(|p| p.output == output).collect();
            sort_layout(&mut ports, |p| (p.output, &p.public));
            let line = |p: &&TwinPort| {
                let ty = schema_type(&p.leaves).map_err(BuildFault)?;
                Ok(format!("\n    (port \"{}\" {ty} {})", p.public, place(p)))
            };
            let lines: Result<Vec<String>, BuildFault> = ports.iter().map(line).collect();
            Ok(lines?.concat())
        };
        Ok(format!(
            "(schema 1\n  (top \"{}\")\n  (domains{quoted})\n  (events{events})\n  (timing before-edge)\n  (input{reset}{})\n  (output{}))\n",
            emitted(ROOT, &self.top, &self.args),
            side(false)?,
            side(true)?
        ))
    }
}

/// The schema type of a port with the leaves `leaves`. A port of type `()`
/// has no leaf. An enum has the leaf `.tag` and, for a payload, the leaf
/// `.payload`. Another port is one scalar, and `UInt[1]` is not `bool`. The
/// builder makes no other port, so another list of leaves is a fault: a
/// record or an array must not read as an enum.
fn schema_type(leaves: &[(String, Scalar)]) -> Result<String, Fault> {
    let names: Vec<&str> = leaves.iter().map(|(suffix, _)| suffix.as_str()).collect();
    Ok(match (names.as_slice(), leaves) {
        ([], _) => "(tuple)".to_owned(),
        ([""], [(_, Scalar::Bool)]) => "bool".to_owned(),
        ([""], [(_, Scalar::UInt(w))]) => format!("(uint {w})"),
        ([""], [(_, Scalar::SInt(w))]) => format!("(sint {w})"),
        ([".tag"], [(_, Scalar::UInt(w))]) => format!("(enum {w} 0)"),
        ([".tag", ".payload"], [(_, Scalar::UInt(w)), (_, Scalar::UInt(p))]) => {
            format!("(enum {w} {p})")
        }
        _ => return Err(Fault::Type),
    })
}

/// The items of the twin of `program` and its top selection.
#[cfg(test)]
pub(crate) fn twin_items(program: &Program) -> (Vec<Item>, String) {
    let scope = Scope::new(&program.items).unwrap_or_default();
    match walk(&program.items, &program.top, &program.args, scope) {
        Some(w) => (w.items, w.top),
        None => (program.items.clone(), program.top()),
    }
}

/// The ports of the module `top` at the arguments `args`, from the walk of
/// the twin: it unrolls each loop, branch, and helper call, so the lists
/// follow the port layout of front-end spec 7.5 without a second unroller.
///
/// # Errors
///
/// Returns the fault of a static position that the checks of the builder
/// exclude.
pub(crate) fn ports(items: &[Item], top: &str, args: &[Value]) -> Result<Ports, Fault> {
    let w = walk(items, top, args, Scope::new(items)?).ok_or(Fault::Type)?;
    if w.fault {
        return Err(Fault::Type);
    }
    let side = |output: bool| {
        let mut ports: Vec<&TwinPort> = w.ports.iter().filter(|p| p.output == output).collect();
        sort_layout(&mut ports, |p| (p.output, &p.public));
        ports
            .into_iter()
            .flat_map(|p| {
                p.leaves
                    .iter()
                    .map(|(suffix, t)| (format!("{}{suffix}", p.public), *t))
            })
            .collect()
    };
    Ok(Ports {
        clocked: w.clocked,
        domains: w.domains,
        inputs: side(false),
        outputs: side(true),
    })
}

/// What the walk from the top instantiation gives.
struct Walked {
    items: Vec<Item>,
    top: String,
    clocked: bool,
    domains: Vec<String>,
    ports: Vec<TwinPort>,
    /// Whether a static position of a port had no value.
    fault: bool,
}

/// The twin items of the module `top` at `args`, or `None` if its
/// arguments have no twin name.
fn walk(items: &[Item], top: &str, args: &[Value], scope: Scope) -> Option<Walked> {
    let mut w = Writer {
        items,
        scope,
        named: BTreeSet::new(),
        queue: VecDeque::new(),
        hw_values: items
            .iter()
            .filter_map(|item| match item {
                Item::HwFnValue { name, target, .. } => Some((name.clone(), target.clone())),
                _ => None,
            })
            .collect(),
        calls: 0,
        lists: BTreeMap::new(),
        enums: items
            .iter()
            .filter_map(|item| match item {
                Item::Enum(def) => Some((def.name.clone(), def.clone())),
                _ => None,
            })
            .collect(),
        in_top: false,
        clocked: false,
        domains: Vec::new(),
        domain: None,
        ports: Vec::new(),
        fault: Cell::new(false),
        hoisted: Vec::new(),
    };
    let top = w.specialize(top, args)?;
    let helpers: Vec<Item> = items
        .iter()
        .filter_map(|item| match item {
            Item::Helper {
                name,
                params,
                mut_first,
                ret,
                body,
                result,
            } if !is_resource_helper(name) => {
                let mut f = Frame::default();
                Some(Item::Helper {
                    name: name.clone(),
                    params: params
                        .iter()
                        .map(|(n, t)| (n.clone(), w.fty(t, &f)))
                        .collect(),
                    mut_first: *mut_first,
                    ret: w.fty(ret, &f),
                    body: w.stmts(body, &mut f),
                    result: w.hexpr(result, &f),
                })
            }
            _ => None,
        })
        .collect();
    let mut modules = Vec::new();
    while let Some((name, module, args)) = w.queue.pop_front() {
        // The top is the first instantiation of the queue.
        w.in_top = modules.is_empty();
        modules.push(w.module(name, &module, &args));
    }
    let enums = items
        .iter()
        .filter(|item| matches!(item, Item::Enum(_)))
        .cloned();
    Some(Walked {
        items: enums.chain(helpers).chain(modules).collect(),
        top: format!("{top}()"),
        clocked: w.clocked,
        domains: w.domains,
        ports: w.ports,
        fault: w.fault.get(),
    })
}

/// The suffix of a twin module name for a static argument: decimal, `5n` for
/// `-5`, `1b` or `0b`, and the item name of a function. It is the name of
/// the twin only; the emitted name of an instantiation is in `emitted.rs`.
/// A container argument has no suffix, and the builder never makes one.
fn token(v: &Value) -> Option<String> {
    match v {
        Value::Int(n) | Value::UInt(_, n) | Value::SInt(_, n) if n.sign() == Sign::Minus => {
            Some(format!("{}n", n.magnitude()))
        }
        Value::Int(n) | Value::UInt(_, n) | Value::SInt(_, n) => Some(n.to_string()),
        Value::Bool(true) => Some("1b".to_owned()),
        Value::Bool(false) => Some("0b".to_owned()),
        Value::Function(item, _) => Some(item.clone()),
        Value::Tuple(_)
        | Value::Array(_)
        | Value::Str(_)
        | Value::List(..)
        | Value::Record(..)
        | Value::Enum(..) => None,
    }
}

/// A static value as a literal, if it has one: a finite integer has none,
/// so a record of hardware data has none.
fn literal(v: Value) -> Option<SExpr> {
    let bits = v.bits();
    let all = |xs: Vec<Value>| xs.into_iter().map(literal).collect::<Option<Vec<_>>>();
    Some(match v {
        Value::Int(n) => SExpr::Int(n, Radix::Dec),
        Value::Bool(b) => SExpr::Bool(b),
        Value::Tuple(xs) => SExpr::Tuple(all(xs)?),
        Value::Array(xs) => SExpr::Array(all(xs)?),
        Value::UInt(..) | Value::SInt(..) | Value::List(..) => return None,
        Value::Str(s) => SExpr::Str(s),
        Value::Function(item, _) => SExpr::Name(item),
        Value::Record(rt, xs) => {
            let targs = all(rt.args.clone())?;
            SExpr::Record(rt.name.clone(), targs, all(xs)?)
        }
        Value::Enum(def, ..) => {
            let bits = SExpr::Int(BigInt::from(bits), Radix::Dec);
            let finite = SExpr::Convert(STy::UInt(def.data_bits()), Box::new(bits));
            SExpr::Unpack(def.name.clone(), Box::new(finite))
        }
    })
}

/// The scope of a frame: its static env, the twin name of each hardware
/// name that it declares, and the suffix of its declarations.
#[derive(Clone, Default)]
struct Frame {
    env: Env,
    names: BTreeMap<String, String>,
    /// The resource that each handle formal of an inlined helper names.
    handles: BTreeMap<String, HVal>,
    /// The struct of each record of hardware data that the frame declares.
    records: BTreeMap<String, String>,
    suffix: String,
}

/// What a handle formal names in the twin: a resource, or the input of a
/// child.
#[derive(Clone)]
enum HVal {
    Res(String),
    /// The instance and the port.
    Port(String, String),
    /// The elements of a tuple, an array, or a list of handles.
    Seq(Vec<HVal>),
    /// A struct of handles: its fields by name.
    Rec(Vec<(String, HVal)>),
}

impl Frame {
    fn declare(&mut self, name: &str) -> String {
        let twin = format!("{name}{}", self.suffix);
        self.names.insert(name.to_owned(), twin.clone());
        twin
    }

    fn name(&self, name: &str) -> String {
        match self.handles.get(name) {
            Some(HVal::Res(twin)) => twin.clone(),
            _ => self
                .names
                .get(name)
                .cloned()
                .unwrap_or_else(|| name.to_owned()),
        }
    }

    /// The target of `name :=`.
    fn target(&self, name: &str) -> Place {
        match self.handles.get(name) {
            Some(HVal::Port(u, p)) => Place::Field(u.clone(), p.clone()),
            _ => Place::Name(self.name(name)),
        }
    }
}

struct Writer<'a> {
    items: &'a [Item],
    scope: Scope,
    /// The specialized module names so far.
    named: BTreeSet<String>,
    /// The specializations to write: name, module, and arguments.
    queue: VecDeque<(String, String, Vec<Value>)>,
    /// The helper that each function value of a helper holds.
    hw_values: BTreeMap<String, String>,
    /// The enums of the program.
    enums: BTreeMap<String, EnumDef>,
    /// The helper calls that the twin has inlined.
    calls: u32,
    /// The elements of each list of handles of the module, in push order.
    /// A push in a loop body must reach the list of the module, so the
    /// lists live here and not in a frame.
    lists: BTreeMap<String, Vec<HVal>>,
    /// Whether the module under the walk is the top.
    in_top: bool,
    /// Whether the top is clocked.
    clocked: bool,
    /// The domain formals of a top with two or more domains.
    domains: Vec<String>,
    /// The annotation of the declaration under the walk.
    domain: Option<String>,
    /// The ports of the top, in the order of the walk.
    ports: Vec<TwinPort>,
    /// Whether a port had no concrete type, name, or key.
    fault: Cell<bool>,
    /// The port declarations of the module under the walk. A port that a
    /// loop or a branch declares would leave the scope of a later block, so
    /// the twin declares every port at the start of its module.
    hoisted: Vec<Stmt>,
}

impl Writer<'_> {
    /// The name of module `module` at `args`; a new one joins the queue.
    fn specialize(&mut self, module: &str, args: &[Value]) -> Option<String> {
        let tokens = args.iter().map(token).collect::<Option<Vec<_>>>()?;
        let name: String = std::iter::once(module.to_owned())
            .chain(tokens)
            .collect::<Vec<_>>()
            .join("_");
        if self.named.insert(name.clone()) {
            self.queue
                .push_back((name.clone(), module.to_owned(), args.to_vec()));
        }
        Some(name)
    }

    /// The specialized module `name`: module `module` at `args`.
    fn module(&mut self, name: String, module: &str, args: &[Value]) -> Item {
        let Some((params, clocked, body)) = module_of(self.items, module) else {
            return Item::Module {
                name,
                params: Vec::new(),
                clocked: false,
                domains: Vec::new(),
                body: vec![Stmt::Error(format!("no module {module}"))],
            };
        };
        self.lists.clear();
        let domains = domains_of(self.items, module).to_vec();
        if self.in_top {
            self.clocked = clocked;
            self.domains.clone_from(&domains);
        }
        self.hoisted.clear();
        let mut fr = Frame {
            env: Env::of(params, args),
            ..Frame::default()
        };
        let stmts = self.stmts(body, &mut fr);
        Item::Module {
            name,
            params: Vec::new(),
            clocked,
            domains,
            body: std::mem::take(&mut self.hoisted)
                .into_iter()
                .chain(stmts)
                .collect(),
        }
    }

    /// Notes a port of the top. `t` has a literal width, and an empty
    /// entry has none.
    fn record(&mut self, public: Public, name: &str, output: bool, t: Option<&Ty>) {
        if !self.in_top {
            return;
        }
        let leaves = match t {
            Some(t) => leaves("", t, &Env::default(), &self.scope),
            None => Ok(Vec::new()),
        };
        match leaves {
            Ok(leaves) => self.ports.push(TwinPort {
                public,
                name: name.to_owned(),
                output,
                leaves,
                domain: self.domain.clone(),
            }),
            Err(_) => self.fault.set(true),
        }
    }

    /// The key `e` as the number of an entry, if it is one.
    fn index(&self, e: &SExpr, fr: &Frame) -> Option<u32> {
        match self.value(e, fr)? {
            Value::Int(n) => u32::try_from(n).ok(),
            _ => None,
        }
    }

    /// The `String` that `e` gives.
    fn string(&self, e: &SExpr, fr: &Frame) -> Option<String> {
        match self.value(e, fr)? {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    /// The public name of the port `p`, and its name in the twin: a scalar
    /// port keeps its name, and the entry `req[3]` becomes `req_3`. A
    /// generated name has no `_`, so no other name of the twin is the same.
    fn public(&self, p: &Port, fr: &Frame) -> Option<(Public, String)> {
        let entry = |base: String, k: u32| {
            let name = entry_name(&base, k);
            (Public { base, key: Some(k) }, name)
        };
        let scalar = |base: String| (Public::scalar(&base), base);
        match (&p.key, &p.public) {
            (Some(k), None) => Some(entry(p.name.clone(), self.index(k, fr)?)),
            (None, None) => Some(scalar(p.name.clone())),
            (None, Some(SExpr::PortKey(name, true, k))) => {
                Some(entry(self.string(name, fr)?, self.index(k, fr)?))
            }
            (None, Some(SExpr::PortKey(name, false, _))) => Some(scalar(self.string(name, fr)?)),
            (None, Some(key)) => Some(scalar(self.string(key, fr)?)),
            (Some(_), Some(_)) => None,
        }
    }

    /// A port with a key: it goes to the start of the module. The binder
    /// of a scalar port names it in the frame.
    fn port(&mut self, p: &Port, fr: &mut Frame) {
        let ty = match &p.ty {
            PTy::Data(t) => Some(self.ty(t, fr)),
            PTy::Unit => None,
        };
        let Some((public, name)) = self.public(p, fr) else {
            self.fault.set(true);
            return;
        };
        if p.key.is_none() {
            fr.names.insert(p.name.clone(), name.clone());
        }
        self.record(public, &name, p.output, ty.as_ref());
        self.hoisted.push(match ty {
            Some(t) if p.output => Stmt::Output(name, t),
            Some(t) => Stmt::Input(name, t),
            None => Stmt::Port(Port {
                output: p.output,
                name,
                key: None,
                public: None,
                ty: PTy::Unit,
            }),
        });
    }

    /// The name in the twin of the entry `fam[key]` of the frame `fr`. A
    /// key with no value is a fault of the builder, and the name keeps the
    /// family.
    fn entry(&self, fam: &str, key: &SExpr, fr: &Frame) -> String {
        self.index(key, fr).map_or_else(
            || {
                self.fault.set(true);
                fam.to_owned()
            },
            |k| entry_name(fam, k),
        )
    }

    fn value(&self, e: &SExpr, fr: &Frame) -> Option<Value> {
        eval(e, &fr.env, &self.scope).ok()
    }

    fn fold(&self, e: &SExpr, fr: &Frame) -> SExpr {
        self.value(e, fr)
            .and_then(literal)
            .unwrap_or_else(|| e.clone())
    }

    /// The type of a formal or a result of a helper that stays in the twin:
    /// a data type, because the twin inlines each other helper.
    fn fty(&self, t: &FTy, fr: &Frame) -> FTy {
        match t {
            FTy::Data(t) => FTy::Data(self.ty(t, fr)),
            other => other.clone(),
        }
    }

    fn ty(&self, t: &Ty, fr: &Frame) -> Ty {
        match t {
            Ty::Bool => Ty::Bool,
            Ty::UInt(w) => Ty::UInt(self.fold(w, fr)),
            Ty::SInt(w) => Ty::SInt(self.fold(w, fr)),
            Ty::Enum(name) => Ty::Enum(name.clone()),
            Ty::Rec(name) => Ty::Rec(name.clone()),
            Ty::Query(t, _) => self.ty(t, fr),
        }
    }

    /// A hardware `match` as a chain of `if` expressions. The twin has no
    /// `match`, so the run oracle tests the lowering of `match` against
    /// the lowering of `if`, compares, `resize`, and shifts. An enum
    /// scrutinee compares `resize(UInt[W], reinterpret(UInt[D], s))` with
    /// the tag. A binder is the `resize` of the shifted bits, and a signed
    /// binder is the `reinterpret` of that `resize` (ADR 0025).
    fn chain(&self, m: &Match<HExpr, HExpr>, fr: &Frame) -> HExpr {
        let scrutinee = self.hexpr(&m.scrutinee, fr);
        let mut arms: Vec<(Option<HExpr>, HExpr)> = Vec::new();
        for (pattern, arm) in &m.arms {
            let arm = self.hexpr(arm, fr);
            arms.push(self.arm_test(pattern, &scrutinee, arm));
        }
        // The last arm needs no test: `_`, or the arm that completes the
        // match.
        let Some((_, last)) = arms.pop() else {
            panic!("a match of the builder has no arm");
        };
        arms.into_iter().rev().fold(last, |rest, (test, arm)| {
            let Some(test) = test else {
                panic!("a match of the builder has a `_` before its last arm");
            };
            HExpr::If(Box::new(test), Box::new(arm), Box::new(rest))
        })
    }

    /// `E::V(a, b)` as `reinterpret(E, bits)`: the tag, and each payload
    /// value shifted to its offset (ADR 0025). The twin thus packs the
    /// payload on its own, not through the constructor of the front end.
    fn constructor(&self, e: &str, v: &str, args: &[HExpr], fr: &Frame) -> HExpr {
        let Some(variant) = self.enums.get(e).and_then(|def| def.variant(v)) else {
            panic!("a constructor of the builder names no variant: {e}::{v}");
        };
        let def = &self.enums[e];
        let d = def.data_bits();
        let uint = |w: u32| Ty::UInt(SExpr::Int(BigInt::from(w), Radix::Dec));
        let constant = |n: BigUint| HExpr::Make(uint(d), SExpr::Int(BigInt::from(n), Radix::Dec));
        let mut fixed = variant.tag.clone();
        let mut parts = Vec::new();
        for (arg, (at, t)) in args.iter().zip(variant.leaves()) {
            let off = def.tag_width + at;
            if let HExpr::Static(s) = arg {
                let Some(value) = self.value(s, fr) else {
                    panic!("a static payload of the builder faults");
                };
                let Ok(bits) = leaf_bits(t, value) else {
                    panic!("a static payload of the builder does not fit");
                };
                fixed |= bits << off;
                continue;
            }
            let arg = self.hexpr(arg, fr);
            let shift = |x: HExpr| {
                let k = HExpr::Static(SExpr::Int(BigInt::from(off), Radix::Dec));
                HExpr::Binary(HBin::Shl, Box::new(x), Box::new(k))
            };
            parts.push(match t {
                Scalar::Bool => {
                    let (one, zero) = (constant(BigUint::from(1u8)), constant(BigUint::ZERO));
                    shift(HExpr::If(Box::new(arg), Box::new(one), Box::new(zero)))
                }
                Scalar::UInt(_) => shift(HExpr::Resize(uint(d), Box::new(arg))),
                Scalar::SInt(w) => {
                    let bits = HExpr::Reinterpret(uint(w), Box::new(arg));
                    shift(HExpr::Resize(uint(d), Box::new(bits)))
                }
            });
        }
        let bits = parts.into_iter().fold(constant(fixed), |acc, p| {
            HExpr::Binary(HBin::Or, Box::new(acc), Box::new(p))
        });
        HExpr::Reinterpret(Ty::Enum(e.to_owned()), Box::new(bits))
    }

    /// The test of an arm, and its value with the binders replaced.
    fn arm_test(&self, pattern: &Pattern, s: &HExpr, arm: HExpr) -> (Option<HExpr>, HExpr) {
        let eq =
            |a: HExpr, b: SExpr| HExpr::Binary(HBin::Eq, Box::new(a), Box::new(HExpr::Static(b)));
        match pattern {
            Pattern::Wild => (None, arm),
            // A list has no binder, so its test is the `||` of the tests of its patterns.
            Pattern::List(ps) => {
                let tests = ps.iter().filter_map(|p| self.arm_test(p, s, arm.clone()).0);
                let test = tests.reduce(|a, b| HExpr::Binary(HBin::Lor, Box::new(a), Box::new(b)));
                (test, arm)
            }
            Pattern::Bool(b) => (Some(eq(s.clone(), SExpr::Bool(*b))), arm),
            Pattern::Int(n, _) => (Some(eq(s.clone(), SExpr::Int(n.clone(), Radix::Dec))), arm),
            Pattern::Variant(e, v, binders) => {
                let Some(variant) = self.enums.get(e).and_then(|def| def.variant(v)) else {
                    panic!("a pattern of the builder names no variant: {e}::{v}");
                };
                let def = &self.enums[e];
                let uint = |w: u32| Ty::UInt(SExpr::Int(BigInt::from(w), Radix::Dec));
                let bits = HExpr::Reinterpret(uint(def.data_bits()), Box::new(s.clone()));
                let tag = HExpr::Resize(uint(def.tag_width), Box::new(bits.clone()));
                let test = eq(
                    tag,
                    SExpr::Int(BigInt::from(variant.tag.clone()), Radix::Dec),
                );
                let mut map = BTreeMap::new();
                for (b, (at, t)) in binders.iter().zip(variant.leaves()) {
                    if let Some(b) = b {
                        let off = def.tag_width + at;
                        map.insert(b.clone(), leaf(&bits, off, t));
                    }
                }
                (Some(test), subst(&arm, &map))
            }
        }
    }

    fn hexpr(&self, e: &HExpr, fr: &Frame) -> HExpr {
        if let Some((root, path)) = self.record_path(e, fr) {
            return HExpr::Name(format!("{}_{}", fr.name(&root), path.join("_")));
        }
        // A static condition selects one arm, so the other arm has no value
        // in the frame (a key can be out of range there).
        if let HExpr::If(c, then, els) = e
            && let HExpr::Static(cond) = &**c
            && let Some(Value::Bool(taken)) = self.value(cond, fr)
        {
            return self.hexpr(if taken { then } else { els }, fr);
        }
        let sub = |a: &HExpr| Box::new(self.hexpr(a, fr));
        match e {
            HExpr::Name(n) => HExpr::Name(fr.name(n)),
            HExpr::Field(u, q) if matches!(fr.handles.get(u), Some(HVal::Rec(_))) => {
                self.leaf(e, fr)
            }
            HExpr::Field(u, q) => HExpr::Field(fr.name(u), q.clone()),
            HExpr::Static(s) => HExpr::Static(self.fold(s, fr)),
            HExpr::Make(t, s) => HExpr::Make(self.ty(t, fr), self.fold(s, fr)),
            HExpr::Unary(op, a) => HExpr::Unary(*op, sub(a)),
            HExpr::Binary(op, a, b) => HExpr::Binary(*op, sub(a), sub(b)),
            HExpr::If(c, a, b) => HExpr::If(sub(c), sub(a), sub(b)),
            HExpr::Resize(t, a) => HExpr::Resize(self.ty(t, fr), sub(a)),
            HExpr::Reinterpret(t, a) => match self.record_path(a, fr) {
                Some((root, path)) if path.is_empty() => self.record_bits(&root, fr),
                _ => HExpr::Reinterpret(self.ty(t, fr), sub(a)),
            },
            HExpr::Call(g, args) => {
                // A call through a function value is a call of its helper.
                let g = self.hw_values.get(g).unwrap_or(g);
                HExpr::Call(g.clone(), args.iter().map(|a| self.hexpr(a, fr)).collect())
            }
            HExpr::Match(m) => self.chain(m, fr),
            HExpr::Ctor(e, v, args) => self.constructor(e, v, args, fr),
            HExpr::Receiver(recv, g, args) => HExpr::Receiver(
                sub(recv),
                g.clone(),
                args.iter().map(|a| self.hexpr(a, fr)).collect(),
            ),
            HExpr::Unit => HExpr::Unit,
            HExpr::ReadPort {
                mem,
                addr,
                en,
                receiver,
            } => HExpr::ReadPort {
                mem: fr.name(mem),
                addr: sub(addr),
                en: sub(en),
                receiver: *receiver,
            },
            HExpr::Index(..) | HExpr::Select(..) => self.leaf(e, fr),
            HExpr::Read(h) => HExpr::Read(sub(h)),
            HExpr::Tuple(_) | HExpr::Array(_) | HExpr::Record(..) => {
                panic!("a literal of handles reads as data: {e:?}")
            }
            HExpr::Entry(fam, k) => HExpr::Name(self.entry(fam, k, fr)),
            HExpr::Member(b, q) => HExpr::Field(self.instance_of(b, fr), q.clone()),
            HExpr::ChildEntry(u, fam, k) => {
                HExpr::Field(self.instance_of(u, fr), self.entry(fam, k, fr))
            }
            HExpr::FieldOf(b, k) => self.hexpr(&self.selection(b, k, fr), fr),
        }
    }

    /// The ordinary selection that `@field(base, key)` stands for: the
    /// field or the port of a `String` or a scalar `PortKey`, the entry of
    /// an indexed `PortKey`, and the element of a `Nat`. The twin has no
    /// `@field`, so it resolves each selection as the builder wrote it
    /// before the spelling.
    fn selection(&self, base: &HExpr, key: &SExpr, fr: &Frame) -> HExpr {
        let named = |f: String| match base {
            HExpr::Name(u) => HExpr::Field(u.clone(), f),
            b => HExpr::Member(Box::new(b.clone()), f),
        };
        let text = |e: &SExpr| match self.value(e, fr) {
            Some(Value::Str(s)) => Some(s),
            _ => None,
        };
        let found = match key {
            SExpr::PortKey(name, true, k) => {
                text(name).map(|n| HExpr::ChildEntry(Box::new(base.clone()), n, (**k).clone()))
            }
            SExpr::PortKey(name, false, _) => text(name).map(named),
            k => match self.value(k, fr) {
                Some(Value::Str(f)) => Some(named(f)),
                Some(Value::Int(_)) => Some(HExpr::Index(Box::new(base.clone()), k.clone())),
                _ => None,
            },
        };
        found.unwrap_or_else(|| {
            self.fault.set(true);
            base.clone()
        })
    }

    /// The handle that the actual `e` of a handle formal names. A container
    /// selects its element here, so the twin has no container.
    fn handle(&self, e: &HExpr, fr: &Frame) -> HVal {
        let seq = |b: &HExpr| match self.handle(b, fr) {
            HVal::Seq(xs) => xs,
            _ => panic!("a selection of the builder is on no container: {e:?}"),
        };
        match e {
            HExpr::Name(n) => match (fr.handles.get(n), self.lists.get(n)) {
                (Some(h), _) => h.clone(),
                (None, Some(xs)) => HVal::Seq(xs.clone()),
                (None, None) => HVal::Res(fr.name(n)),
            },
            HExpr::Field(u, f) => match fr.handles.get(u) {
                Some(HVal::Rec(fields)) => fields.iter().find(|(n, _)| n == f).map_or_else(
                    || panic!("a field of the builder is missing: {e:?}"),
                    |(_, h)| h.clone(),
                ),
                _ => HVal::Port(fr.name(u), f.clone()),
            },
            HExpr::Member(b, f) => match self.handle(b, fr) {
                HVal::Rec(fields) => fields.into_iter().find(|(n, _)| n == f).map_or_else(
                    || panic!("a field of the builder is missing: {e:?}"),
                    |(_, h)| h,
                ),
                HVal::Res(n) => HVal::Port(n, f.clone()),
                _ => panic!("a member of the builder is on no struct or instance: {e:?}"),
            },
            HExpr::ChildEntry(b, fam, k) => match self.handle(b, fr) {
                HVal::Res(n) => HVal::Port(n, self.entry(fam, k, fr)),
                _ => panic!("an entry of the builder is on no instance: {e:?}"),
            },
            HExpr::Call(g, args) => {
                let Some((params, _, _, result)) = helper_of(self.items, g) else {
                    panic!("a call of the builder names no helper: {e:?}");
                };
                let mut inner = Frame::default();
                for ((n, _), a) in params.iter().zip(args) {
                    inner.handles.insert(n.clone(), self.handle(a, fr));
                }
                self.handle(result, &inner)
            }
            HExpr::FieldOf(b, k) => self.handle(&self.selection(b, k, fr), fr),
            HExpr::Select(b, k) => seq(b)
                .get(*k as usize)
                .cloned()
                .unwrap_or_else(|| panic!("a selection of the builder is out of range: {e:?}")),
            HExpr::Index(b, i) => match self.value(i, fr) {
                Some(Value::Int(i)) => usize::try_from(i)
                    .ok()
                    .and_then(|i| seq(b).get(i).cloned())
                    .unwrap_or_else(|| panic!("an index of the builder is out of range: {e:?}")),
                _ => panic!("an index of the builder is not static: {e:?}"),
            },
            HExpr::Tuple(xs) | HExpr::Array(xs) => {
                HVal::Seq(xs.iter().map(|x| self.handle(x, fr)).collect())
            }
            HExpr::Record(name, xs) => {
                let fields = self.items.iter().find_map(|item| match item {
                    Item::Struct(def) if def.name == *name => Some(&def.fields),
                    _ => None,
                });
                let Some(fields) = fields else {
                    panic!("a record of the builder names no struct: {name}");
                };
                HVal::Rec(
                    fields
                        .iter()
                        .zip(xs)
                        .map(|((f, _), x)| (f.clone(), self.handle(x, fr)))
                        .collect(),
                )
            }
            _ => panic!("a handle of the builder is no name or selection: {e:?}"),
        }
    }

    /// The name of the resource that the selection `e` of a container of
    /// handles names, read as data.
    fn leaf(&self, e: &HExpr, fr: &Frame) -> HExpr {
        match self.handle(e, fr) {
            HVal::Res(n) => HExpr::Name(n),
            _ => panic!("a read of the builder is on no register or wire: {e:?}"),
        }
    }

    /// The twin name of the instance that `e` names: the instance itself,
    /// or a container of handles that holds it.
    fn instance_of(&self, e: &HExpr, fr: &Frame) -> String {
        match self.handle(e, fr) {
            HVal::Res(n) => n,
            _ => panic!("a read of the builder is on no instance: {e:?}"),
        }
    }

    /// The `:=` target for the handle `h`.
    fn place(h: HVal) -> Place {
        match h {
            HVal::Res(n) => Place::Name(n),
            HVal::Port(u, p) => Place::Field(u, p),
            HVal::Seq(_) | HVal::Rec(_) => panic!("a target of the builder is a container"),
        }
    }

    fn stmts(&mut self, body: &[Stmt], fr: &mut Frame) -> Vec<Stmt> {
        let mut out = Vec::new();
        for s in body {
            self.stmt(s, fr, &mut out);
        }
        out
    }

    /// The block of `body` in a nested frame of `fr` with `suffix`.
    fn block(&mut self, body: &[Stmt], fr: &Frame, env: Env, suffix: String) -> Stmt {
        let mut inner = Frame {
            env,
            names: fr.names.clone(),
            handles: fr.handles.clone(),
            records: fr.records.clone(),
            suffix,
        };
        Stmt::Block(self.stmts(body, &mut inner))
    }

    fn stmt(&mut self, s: &Stmt, fr: &mut Frame, out: &mut Vec<Stmt>) {
        match s {
            Stmt::Dom(dom, inner) => self.domain_part(dom, inner, fr, out),
            Stmt::Input(n, t) => {
                let t = self.ty(t, fr);
                self.record(Public::scalar(n), n, false, Some(&t));
                out.push(Stmt::Input(n.clone(), t));
            }
            Stmt::Output(n, t) => {
                let t = self.ty(t, fr);
                self.record(Public::scalar(n), n, true, Some(&t));
                out.push(Stmt::Output(n.clone(), t));
            }
            Stmt::Port(p) => self.port(p, fr),
            Stmt::Reg(n, Ty::Rec(def), reset) => self.record_reg(n, def, reset, fr, out),
            Stmt::Wire(n, Ty::Rec(def)) => self.record_wire(n, def, fr, out),
            Stmt::Connect(Place::Name(n), value) if fr.records.contains_key(n) => {
                let mut leaves = Vec::new();
                self.record_values(value, &mut Vec::new(), &mut leaves);
                for (path, v) in leaves {
                    let leaf = format!("{}_{}", fr.name(n), path.join("_"));
                    out.push(Stmt::Connect(Place::Name(leaf), self.hexpr(&v, fr)));
                }
            }
            Stmt::Reg(n, t, reset) => {
                let (t, reset) = (self.ty(t, fr), self.fold(reset, fr));
                out.push(Stmt::Reg(fr.declare(n), t, reset));
            }
            Stmt::Wire(n, t) => {
                let t = self.ty(t, fr);
                out.push(Stmt::Wire(fr.declare(n), t));
            }
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
            } => self.let_stmt((name, *mutable, ty.as_ref(), value), fr, out),
            Stmt::StaticLet(..)
            | Stmt::MutLet(..)
            | Stmt::Push(..)
            | Stmt::PopLet(..)
            | Stmt::MutCall { .. }
            | Stmt::PlaceCall { .. } => {
                if exec_static(s, &mut fr.env, &self.scope).is_err() {
                    out.push(s.clone());
                }
            }
            Stmt::Assign(n, v) => out.push(Stmt::Assign(fr.name(n), self.hexpr(v, fr))),
            Stmt::Connect(place, v) => {
                let place = match place {
                    Place::Name(n) => fr.target(n),
                    Place::Field(u, p) => match fr.handles.get(u) {
                        Some(HVal::Rec(_)) => {
                            Writer::place(self.handle(&HExpr::Field(u.clone(), p.clone()), fr))
                        }
                        _ => Place::Field(fr.name(u), p.clone()),
                    },
                    Place::Path(e) => Writer::place(self.handle(e, fr)),
                    Place::Entry(fam, k) => Place::Name(self.entry(fam, k, fr)),
                    Place::ChildEntry(u, fam, k) => {
                        Place::Field(fr.name(u), self.entry(fam, k, fr))
                    }
                };
                out.push(Stmt::Connect(place, self.hexpr(v, fr)));
            }
            Stmt::Instance(u, m, args) => self.instance(s, (u, m, args), fr, out),
            Stmt::If(c, then, els) => match self.value(c, fr) {
                Some(Value::Bool(taken)) => {
                    let branch = if taken { Some(then) } else { els.as_ref() };
                    if let Some(branch) = branch {
                        let block = self.block(branch, fr, fr.env.clone(), fr.suffix.clone());
                        emit_block(block, declares_port(branch), out);
                    }
                }
                _ => out.push(s.clone()),
            },
            Stmt::For(binder, lo, hi, body) => self.unroll(s, (binder, lo, hi, body), fr, out),
            Stmt::Assert(c, _) => {
                if self.value(c, fr) != Some(Value::Bool(true)) {
                    out.push(s.clone());
                }
            }
            Stmt::Error(_) => out.push(s.clone()),
            // The twin compares outputs only; a record is no output. A `let`
            // of a type is read by queries only, and the twin has no query.
            Stmt::Diagnostic(..) | Stmt::TypeLet(..) => {}
            Stmt::Block(body) => out.push(self.block(body, fr, fr.env.clone(), fr.suffix.clone())),
            Stmt::Call(f, args) => {
                self.inline(f, args, fr, out);
            }
            Stmt::Forward { inst, ports } => self.forward(inst, ports, fr, out),
            Stmt::Mem(..) | Stmt::WritePort { .. } => self.memory(s, fr, out),
            Stmt::HList(n, _) => {
                self.lists.insert(n.clone(), Vec::new());
            }
            Stmt::HPush(n, h) => {
                let h = self.handle(h, fr);
                self.lists.entry(n.clone()).or_default().push(h);
            }
        }
    }

    /// A declaration with its annotation, or an `instance` with its map. The
    /// twin keeps both, with the domain that a local names.
    fn domain_part(&mut self, dom: &Dom, inner: &Stmt, fr: &mut Frame, out: &mut Vec<Stmt>) {
        let dom = match dom {
            Dom::In(d) => Dom::In(fr.name(d)),
            Dom::With(map) => Dom::With(map.iter().map(|(c, p)| (c.clone(), fr.name(p))).collect()),
        };
        let outer = self.domain.take();
        if let Dom::In(d) = &dom {
            self.domain = Some(d.clone());
        }
        let (start, mut made) = (self.hoisted.len(), Vec::new());
        self.stmt(inner, fr, &mut made);
        self.domain = outer;
        let wrap = |s: Stmt| match s {
            Stmt::Input(..)
            | Stmt::Output(..)
            | Stmt::Port(_)
            | Stmt::Reg(..)
            | Stmt::Wire(..)
            | Stmt::Mem(..)
            | Stmt::Instance(..) => Stmt::Dom(dom.clone(), Box::new(s)),
            s => s,
        };
        let hoisted: Vec<Stmt> = self.hoisted.drain(start..).collect();
        self.hoisted.extend(hoisted.into_iter().map(wrap));
        out.extend(made.into_iter().map(wrap));
    }

    /// The ports that a wrapper forwards, written out: a port with the name
    /// of the child port, and the `:=` between it and the child. The twin has
    /// no loop and no `@ports`.
    fn forward(&mut self, inst: &str, ports: &[FwdPort], fr: &Frame, out: &mut Vec<Stmt>) {
        let child = fr.name(inst);
        for p in ports {
            let name = match p.public.key {
                Some(k) => entry_name(&p.public.base, k),
                None => p.public.base.clone(),
            };
            let at = |n: &str| Place::Field(child.clone(), n.to_owned());
            match &p.ty {
                PTy::Data(t) => {
                    let t = self.ty(t, fr);
                    self.record(p.public.clone(), &name, p.output, Some(&t));
                    let (decl, connect) = if p.output {
                        let read = HExpr::Field(child.clone(), name.clone());
                        (
                            Stmt::Output(name.clone(), t),
                            Stmt::Connect(Place::Name(name.clone()), read),
                        )
                    } else {
                        (
                            Stmt::Input(name.clone(), t),
                            Stmt::Connect(at(&name), HExpr::Name(name.clone())),
                        )
                    };
                    self.hoisted.push(decl);
                    out.push(connect);
                }
                PTy::Unit => {
                    self.record(p.public.clone(), &name, p.output, None);
                    self.hoisted.push(Stmt::Port(Port {
                        output: p.output,
                        name: name.clone(),
                        key: None,
                        public: None,
                        ty: PTy::Unit,
                    }));
                    let connect = if p.output {
                        Stmt::Connect(Place::Name(name), HExpr::Unit)
                    } else {
                        Stmt::Connect(at(&name), HExpr::Unit)
                    };
                    out.push(connect);
                }
            }
        }
    }

    /// A `let`: a literal of handles names its handles, a call of a helper
    /// that takes resources is inlined, and any other value is data.
    fn let_stmt(
        &mut self,
        (name, mutable, ty, value): (&str, bool, Option<&Ty>, &HExpr),
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        if let (Some(Ty::Rec(def)), HExpr::Record(..)) = (ty, value) {
            self.record_let(name, mutable, def, value, fr, out);
            return;
        }
        if let (Some(Ty::Rec(def)), HExpr::Reinterpret(_, bits)) = (ty, value) {
            self.record_unpack(name, def, bits, fr, out);
            return;
        }
        let ty = ty.map(|t| self.ty(t, fr));
        // The twin keeps no container of handles: it selects from them.
        if matches!(value, HExpr::Tuple(_) | HExpr::Array(_) | HExpr::Record(..)) {
            let h = self.handle(value, fr);
            fr.handles.insert(name.to_owned(), h);
            return;
        }
        if let HExpr::Call(f, args) = value
            && is_resource_helper(f)
        {
            self.inline_let(name, mutable, (f, args), fr, out);
            return;
        }
        let value = self.hexpr(value, fr);
        out.push(Stmt::Let {
            name: fr.declare(name),
            mutable,
            ty,
            value,
        });
    }

    /// The struct `name` of hardware data among the items.
    fn data_struct(&self, name: &str) -> Option<&StructDef> {
        self.items.iter().find_map(|item| match item {
            Item::Struct(def) if def.name == name => Some(def),
            _ => None,
        })
    }

    /// The leaves of the record struct `def`: the path of fields and the
    /// type of each. The twin has no record, so it declares one wire or
    /// register for each leaf.
    fn record_leaves(
        &self,
        def: &str,
        fr: &Frame,
        path: &mut Vec<String>,
        out: &mut Vec<(Vec<String>, Ty)>,
    ) {
        let Some(def) = self.data_struct(def) else {
            self.fault.set(true);
            return;
        };
        for (f, t) in &def.fields {
            path.push(f.clone());
            match t {
                FieldTy::UInt(w) => out.push((path.clone(), Ty::UInt(self.fold(w, fr)))),
                FieldTy::SInt(w) => out.push((path.clone(), Ty::SInt(self.fold(w, fr)))),
                FieldTy::Rec(inner) => self.record_leaves(inner, fr, path, out),
                FieldTy::Static(_) | FieldTy::Handle(_) => self.fault.set(true),
            }
            path.pop();
        }
    }

    /// `let mut v: R = R(..);` as one `let` for each leaf.
    fn record_let(
        &mut self,
        n: &str,
        mutable: bool,
        def: &str,
        value: &HExpr,
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        let mut leaves = Vec::new();
        self.record_leaves(def, fr, &mut Vec::new(), &mut leaves);
        let mut values = Vec::new();
        self.record_values(value, &mut Vec::new(), &mut values);
        let name = fr.declare(n);
        fr.records.insert(n.to_owned(), def.to_owned());
        for (path, t) in leaves {
            let Some((_, v)) = values.iter().find(|(p, _)| *p == path) else {
                self.fault.set(true);
                continue;
            };
            out.push(Stmt::Let {
                name: format!("{name}_{}", path.join("_")),
                mutable,
                ty: Some(t),
                value: self.hexpr(v, fr),
            });
        }
    }

    /// The leaves of the record struct `def` with their bit offsets, in packing order: the
    /// first leaf is at the bit 0 (front-end spec 5.1). The last value is the number of bits.
    fn record_layout(&self, def: &str, fr: &Frame) -> (Vec<(Vec<String>, Scalar, u32)>, u32) {
        let mut leaves = Vec::new();
        self.record_leaves(def, fr, &mut Vec::new(), &mut leaves);
        let (mut layout, mut off) = (Vec::new(), 0);
        for (path, t) in leaves {
            let leaf = match &t {
                Ty::UInt(SExpr::Int(w, _)) => u32::try_from(w).ok().map(Scalar::UInt),
                Ty::SInt(SExpr::Int(w, _)) => u32::try_from(w).ok().map(Scalar::SInt),
                _ => None,
            };
            let Some(leaf @ (Scalar::UInt(w) | Scalar::SInt(w))) = leaf else {
                self.fault.set(true);
                continue;
            };
            layout.push((path, leaf, off));
            off += w;
        }
        (layout, off)
    }

    /// `reinterpret(UInt[n], r)` of the record `n` as its leaves, each one shifted to its
    /// offset (ADR 0042). The twin thus packs the record on its own, not through
    /// `reinterpret` of the front end.
    fn record_bits(&self, n: &str, fr: &Frame) -> HExpr {
        let (layout, total) = self.record_layout(&fr.records[n], fr);
        let uint = |w: u32| Ty::UInt(SExpr::Int(BigInt::from(w), Radix::Dec));
        let parts = layout.into_iter().map(|(path, t, off)| {
            let leaf = HExpr::Name(format!("{}_{}", fr.name(n), path.join("_")));
            let bits = match t {
                Scalar::SInt(w) => HExpr::Reinterpret(uint(w), Box::new(leaf)),
                _ => leaf,
            };
            let wide = HExpr::Resize(uint(total), Box::new(bits));
            let k = HExpr::Static(SExpr::Int(BigInt::from(off), Radix::Dec));
            HExpr::Binary(HBin::Shl, Box::new(wide), Box::new(k))
        });
        let joined = parts.reduce(|acc, p| HExpr::Binary(HBin::Or, Box::new(acc), Box::new(p)));
        joined.unwrap_or_else(|| {
            self.fault.set(true);
            HExpr::Unit
        })
    }

    /// `let v: R = reinterpret(R, bits);` as one `let` for each leaf, which reads its bits with
    /// a shift (ADR 0042).
    fn record_unpack(
        &mut self,
        n: &str,
        def: &str,
        bits: &HExpr,
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        let bits = self.hexpr(bits, fr);
        let (layout, _) = self.record_layout(def, fr);
        let name = fr.declare(n);
        fr.records.insert(n.to_owned(), def.to_owned());
        for (path, t, off) in layout {
            out.push(Stmt::Let {
                name: format!("{name}_{}", path.join("_")),
                mutable: false,
                ty: None,
                value: leaf(&bits, off, t),
            });
        }
    }

    /// `wire w: R;` as one wire for each leaf.
    fn record_wire(&mut self, n: &str, def: &str, fr: &mut Frame, out: &mut Vec<Stmt>) {
        let mut leaves = Vec::new();
        self.record_leaves(def, fr, &mut Vec::new(), &mut leaves);
        let name = fr.declare(n);
        fr.records.insert(n.to_owned(), def.to_owned());
        for (path, t) in leaves {
            out.push(Stmt::Wire(format!("{name}_{}", path.join("_")), t));
        }
    }

    /// `reg r: R = reset;` as one register for each leaf, with the leaf of
    /// the reset value.
    fn record_reg(
        &mut self,
        n: &str,
        def: &str,
        reset: &SExpr,
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        let mut leaves = Vec::new();
        self.record_leaves(def, fr, &mut Vec::new(), &mut leaves);
        let name = fr.declare(n);
        fr.records.insert(n.to_owned(), def.to_owned());
        let mut resets = Vec::new();
        self.record_resets(reset, &mut Vec::new(), &mut resets);
        for (path, t) in leaves {
            let value = resets
                .iter()
                .find(|(p, _)| *p == path)
                .map(|(_, v)| self.fold(v, fr));
            let Some(value) = value else {
                self.fault.set(true);
                continue;
            };
            out.push(Stmt::Reg(format!("{name}_{}", path.join("_")), t, value));
        }
    }

    /// The reset value of each leaf of a record value `e`, by the path of
    /// its fields. The fields of a struct are in declaration order.
    fn record_resets(
        &self,
        e: &SExpr,
        path: &mut Vec<String>,
        out: &mut Vec<(Vec<String>, SExpr)>,
    ) {
        let SExpr::Record(name, _, fields) = e else {
            out.push((path.clone(), e.clone()));
            return;
        };
        let Some(def) = self.data_struct(name) else {
            self.fault.set(true);
            return;
        };
        for ((f, _), v) in def.fields.iter().zip(fields) {
            path.push(f.clone());
            self.record_resets(v, path, out);
            path.pop();
        }
    }

    /// The value of each leaf of a record value `e` of hardware.
    fn record_values(
        &self,
        e: &HExpr,
        path: &mut Vec<String>,
        out: &mut Vec<(Vec<String>, HExpr)>,
    ) {
        let HExpr::Record(name, fields) = e else {
            out.push((path.clone(), e.clone()));
            return;
        };
        let Some(def) = self.data_struct(name) else {
            self.fault.set(true);
            return;
        };
        for ((f, _), v) in def.fields.iter().zip(fields) {
            path.push(f.clone());
            self.record_values(v, path, out);
            path.pop();
        }
    }

    /// The record of a read and the path of fields from it, if the read
    /// selects a leaf of a record of hardware data.
    fn record_path(&self, e: &HExpr, fr: &Frame) -> Option<(String, Vec<String>)> {
        match e {
            HExpr::Name(n) if fr.records.contains_key(n) => Some((n.clone(), Vec::new())),
            HExpr::Field(u, q) if fr.records.contains_key(u) => Some((u.clone(), vec![q.clone()])),
            HExpr::Member(b, q) => {
                let (root, mut path) = self.record_path(b, fr)?;
                path.push(q.clone());
                Some((root, path))
            }
            HExpr::FieldOf(b, k) => {
                let (root, mut path) = self.record_path(b, fr)?;
                let Some(Value::Str(f)) = self.value(k, fr) else {
                    return None;
                };
                path.push(f);
                Some((root, path))
            }
            _ => None,
        }
    }

    /// A `mem` statement, or a `write_port` call.
    fn memory(&mut self, s: &Stmt, fr: &mut Frame, out: &mut Vec<Stmt>) {
        match s {
            Stmt::Mem(n, t, depth) => {
                let (t, depth) = (self.ty(t, fr), self.fold(depth, fr));
                out.push(Stmt::Mem(fr.declare(n), t, depth));
            }
            Stmt::WritePort {
                mem,
                addr,
                data,
                en,
                receiver,
            } => {
                let [addr, data, en] = [addr, data, en].map(|e| Box::new(self.hexpr(e, fr)));
                let mem = fr.name(mem);
                let receiver = *receiver;
                out.push(Stmt::WritePort {
                    mem,
                    addr,
                    data,
                    en,
                    receiver,
                });
            }
            _ => out.push(s.clone()),
        }
    }

    /// `instance u = m(args);` as an instance of the specialized module.
    /// A fault of the builder keeps the statement `s`.
    fn instance(
        &mut self,
        s: &Stmt,
        (u, m, args): (&str, &str, &[SExpr]),
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        let Some(values) = args
            .iter()
            .map(|a| self.value(a, fr))
            .collect::<Option<Vec<_>>>()
        else {
            out.push(s.clone());
            return;
        };
        let Some(child) = self.specialize(m, &values) else {
            out.push(s.clone());
            return;
        };
        out.push(Stmt::Instance(fr.declare(u), child, Vec::new()));
    }

    /// The bound `hi` of a loop with `len(g)` of a list of handles replaced
    /// by the number of its elements: the evaluator knows no handle.
    fn length(&self, hi: &SExpr, fr: &Frame) -> SExpr {
        let SExpr::Len(inner) = hi else {
            return hi.clone();
        };
        let SExpr::Name(n) = &**inner else {
            return hi.clone();
        };
        let len = match (fr.handles.get(n), self.lists.get(n)) {
            (Some(HVal::Seq(xs)), _) | (None, Some(xs)) => xs.len(),
            _ => return hi.clone(),
        };
        SExpr::Int(BigInt::from(len), Radix::Dec)
    }

    /// One block for each iteration of a `comptime for`. A fault of the
    /// builder keeps the statement `s`.
    fn unroll(
        &mut self,
        s: &Stmt,
        (binder, lo, hi, body): (&str, &SExpr, &SExpr, &[Stmt]),
        fr: &Frame,
        out: &mut Vec<Stmt>,
    ) {
        let hi = self.length(hi, fr);
        let (Some(Value::Int(lo)), Some(Value::Int(hi))) =
            (self.value(lo, fr), self.value(&hi, fr))
        else {
            out.push(s.clone());
            return;
        };
        // A loop that pushes handles keeps its declarations in the scope of
        // the module, where the later calls bind them. Their names carry the
        // iteration, so no two iterations share a name.
        let flat = body.iter().any(|s| matches!(s, Stmt::HPush(..))) || declares_port(body);
        for value in loop_values(&lo, &hi) {
            let suffix = format!(
                "_{binder}_{}{}",
                token(&value).unwrap_or_default(),
                fr.suffix
            );
            let mut env = fr.env.clone();
            env.statics.insert(binder.to_owned(), value);
            let block = self.block(body, fr, env, suffix);
            emit_block(block, flat, out);
        }
    }

    /// `let name = f(args);` of a helper that takes resources: the body, then
    /// a `let` of the result, which has the type of the result of `f`.
    fn inline_let(
        &mut self,
        name: &str,
        mutable: bool,
        call: (&str, &[HExpr]),
        fr: &mut Frame,
        out: &mut Vec<Stmt>,
    ) {
        let (callee, ret, result) = self.inline(call.0, call.1, fr, out);
        let FTy::Data(t) = &ret else {
            let h = self.handle(&result, &callee);
            fr.handles.insert(name.to_owned(), h);
            return;
        };
        let ty = Some(self.ty(t, &callee));
        let value = self.hexpr(&result, &callee);
        out.push(Stmt::Let {
            name: fr.declare(name),
            mutable,
            ty,
            value,
        });
    }

    /// The body of the helper `f` at a call with `args`, appended to `out`.
    /// A data formal becomes a typed `let` of its actual, so the actual
    /// converts as the formal does. A handle formal names the resource of
    /// its actual. Gives the frame of the call, the type of the result, and
    /// the result.
    fn inline(
        &mut self,
        f: &str,
        args: &[HExpr],
        fr: &Frame,
        out: &mut Vec<Stmt>,
    ) -> (Frame, FTy, HExpr) {
        let Some((params, ret, body, result)) = helper_of(self.items, f) else {
            panic!("a call of the builder names no helper: {f}");
        };
        self.calls += 1;
        let mut callee = Frame {
            suffix: format!("_c{}", self.calls),
            ..Frame::default()
        };
        for ((name, t), arg) in params.iter().zip(args) {
            match t {
                FTy::Data(t) => {
                    let ty = self.ty(t, &callee);
                    let value = self.hexpr(arg, fr);
                    out.push(Stmt::Let {
                        name: callee.declare(name),
                        mutable: false,
                        ty: Some(ty),
                        value,
                    });
                }
                // A `comptime` formal is a static value of the callee.
                FTy::Static(_) => match arg {
                    HExpr::Static(e) => match self.value(e, fr) {
                        Some(v) => {
                            callee.env.statics.insert(name.clone(), v);
                        }
                        None => self.fault.set(true),
                    },
                    _ => self.fault.set(true),
                },
                _ => {
                    callee.handles.insert(name.clone(), self.handle(arg, fr));
                }
            }
        }
        let body = self.stmts(body, &mut callee);
        out.extend(body);
        (callee, ret.clone(), result.clone())
    }
}

/// The block `block` in `out`, or its statements if `flat`: a block that
/// declares a port keeps its statements in the scope of the module, next
/// to the hoisted declarations.
fn emit_block(block: Stmt, flat: bool, out: &mut Vec<Stmt>) {
    match block {
        Stmt::Block(inner) if flat => out.extend(inner),
        block => out.push(block),
    }
}

/// Whether `body` declares a port with a key, also in a nested block.
fn declares_port(body: &[Stmt]) -> bool {
    body.iter().any(|s| match s {
        Stmt::Port(_) => true,
        Stmt::If(_, then, els) => declares_port(then) || els.as_deref().is_some_and(declares_port),
        Stmt::For(_, _, _, inner) | Stmt::Block(inner) => declares_port(inner),
        _ => false,
    })
}

/// The payload leaf of type `t` at the bit `off` of `bits`.
fn leaf(bits: &HExpr, off: u32, t: Scalar) -> HExpr {
    let uint = |w: u32| Ty::UInt(SExpr::Int(BigInt::from(w), Radix::Dec));
    let shifted = if off == 0 {
        bits.clone()
    } else {
        let k = HExpr::Static(SExpr::Int(BigInt::from(off), Radix::Dec));
        HExpr::Binary(HBin::Shr, Box::new(bits.clone()), Box::new(k))
    };
    match t {
        Scalar::Bool => {
            let low = HExpr::Resize(uint(1), Box::new(shifted));
            let zero = HExpr::Static(SExpr::Int(BigInt::ZERO, Radix::Dec));
            HExpr::Binary(HBin::Ne, Box::new(low), Box::new(zero))
        }
        Scalar::UInt(w) => HExpr::Resize(uint(w), Box::new(shifted)),
        Scalar::SInt(w) => {
            let low = HExpr::Resize(uint(w), Box::new(shifted));
            let signed = Ty::SInt(SExpr::Int(BigInt::from(w), Radix::Dec));
            HExpr::Reinterpret(signed, Box::new(low))
        }
    }
}

/// `e` with each name of `map` replaced by its expression.
fn subst(e: &HExpr, map: &BTreeMap<String, HExpr>) -> HExpr {
    let sub = |a: &HExpr| Box::new(subst(a, map));
    let all = |xs: &[HExpr]| xs.iter().map(|a| subst(a, map)).collect::<Vec<_>>();
    match e {
        HExpr::Name(n) => map.get(n).cloned().unwrap_or_else(|| e.clone()),
        HExpr::Field(..)
        | HExpr::Static(_)
        | HExpr::Make(..)
        | HExpr::Unit
        | HExpr::Entry(..)
        | HExpr::ChildEntry(..) => e.clone(),
        HExpr::ReadPort {
            mem,
            addr,
            en,
            receiver,
        } => HExpr::ReadPort {
            mem: mem.clone(),
            addr: sub(addr),
            en: sub(en),
            receiver: *receiver,
        },
        HExpr::Tuple(xs) => HExpr::Tuple(all(xs)),
        HExpr::Array(xs) => HExpr::Array(all(xs)),
        HExpr::Record(s, xs) => HExpr::Record(s.clone(), all(xs)),
        HExpr::Index(b, i) => HExpr::Index(sub(b), i.clone()),
        HExpr::Select(b, k) => HExpr::Select(sub(b), *k),
        HExpr::Member(b, f) => HExpr::Member(sub(b), f.clone()),
        HExpr::FieldOf(b, k) => HExpr::FieldOf(sub(b), k.clone()),
        HExpr::Read(h) => HExpr::Read(sub(h)),
        HExpr::Unary(op, a) => HExpr::Unary(*op, sub(a)),
        HExpr::Binary(op, a, b) => HExpr::Binary(*op, sub(a), sub(b)),
        HExpr::If(c, a, b) => HExpr::If(sub(c), sub(a), sub(b)),
        HExpr::Resize(t, a) => HExpr::Resize(t.clone(), sub(a)),
        HExpr::Reinterpret(t, a) => HExpr::Reinterpret(t.clone(), sub(a)),
        HExpr::Call(f, args) => HExpr::Call(f.clone(), all(args)),
        HExpr::Receiver(r, f, args) => HExpr::Receiver(sub(r), f.clone(), all(args)),
        HExpr::Ctor(en, v, args) => HExpr::Ctor(en.clone(), v.clone(), all(args)),
        HExpr::Match(m) => HExpr::Match(Match {
            scrutinee: sub(&m.scrutinee),
            arms: m
                .arms
                .iter()
                .map(|(p, a)| (p.clone(), subst(a, map)))
                .collect(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::super::build::typed;
    use super::super::eval::Value;
    use super::super::program::{
        ComptimeFn, FieldTy, HBin, HExpr, Item, PTy, Place, Port, Ports, Radix, SBin, SExpr, STy,
        Stmt, StructDef, Ty,
    };
    use super::*;

    #[test]
    fn the_schema_lists_the_reset_and_each_port_in_the_layout() {
        assert_eq!(
            crate::program::tests::program().schema().unwrap(),
            "(schema 1\n  (top \"M0$3$5n$1b\")\n  (domains \"clock\")\n  (events)\n  (timing before-edge)\n  (input\n    (reset \"clock\")\n    (port \"i0\" (uint 8) (in \"clock\")))\n  (output\n    (port \"o0\" (uint 8) (in \"clock\"))\n    (port \"o1\" bool (in \"clock\"))))\n"
        );
    }

    #[test]
    fn a_schema_type_follows_the_leaves_of_its_port() {
        let leaf = |suffix: &str, t| (suffix.to_owned(), t);
        let schema_type = |leaves: &[(String, Scalar)]| super::schema_type(leaves).unwrap();
        assert_eq!(schema_type(&[]), "(tuple)");
        assert_eq!(schema_type(&[leaf("", Scalar::UInt(1))]), "(uint 1)");
        assert_eq!(schema_type(&[leaf("", Scalar::SInt(4))]), "(sint 4)");
        assert_eq!(schema_type(&[leaf(".tag", Scalar::UInt(2))]), "(enum 2 0)");
        let payload = [
            leaf(".tag", Scalar::UInt(2)),
            leaf(".payload", Scalar::UInt(9)),
        ];
        assert_eq!(schema_type(&payload), "(enum 2 9)");
        // The leaves of a record, of an array, or of a signed tag are no enum.
        for other in [
            vec![leaf(".a", Scalar::UInt(2))],
            vec![leaf(".a", Scalar::UInt(2)), leaf(".b", Scalar::UInt(9))],
            vec![leaf("", Scalar::Bool), leaf("", Scalar::Bool)],
            vec![leaf(".tag", Scalar::SInt(2))],
            vec![
                leaf(".tag", Scalar::UInt(2)),
                leaf(".payload", Scalar::Bool),
            ],
        ] {
            assert_eq!(super::schema_type(&other), Err(Fault::Type), "{other:?}");
        }
    }
    use num_bigint::BigInt;
    use proptest::prelude::*;
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;

    fn int(n: i64) -> SExpr {
        SExpr::Int(BigInt::from(n), Radix::Dec)
    }

    fn sname(n: &str) -> SExpr {
        SExpr::Name(n.to_owned())
    }

    fn hname(n: &str) -> HExpr {
        HExpr::Name(n.to_owned())
    }

    fn hbin(op: HBin, a: HExpr, b: HExpr) -> HExpr {
        HExpr::Binary(op, Box::new(a), Box::new(b))
    }

    fn sbin(op: SBin, a: SExpr, b: SExpr) -> SExpr {
        SExpr::Binary(op, Box::new(a), Box::new(b))
    }

    fn uint(w: i64) -> Ty {
        Ty::UInt(int(w))
    }

    fn connect(n: &str, v: HExpr) -> Stmt {
        Stmt::Connect(Place::Name(n.to_owned()), v)
    }

    fn mutable(n: &str, v: HExpr) -> Stmt {
        Stmt::Let {
            name: n.to_owned(),
            mutable: true,
            ty: None,
            value: v,
        }
    }

    fn module(name: &str, params: &[(&str, STy)], clocked: bool, body: Vec<Stmt>) -> Item {
        Item::Module {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(n, t)| ((*n).to_owned(), t.clone()))
                .collect(),
            clocked,
            domains: Vec::new(),
            body,
        }
    }

    /// A program of `items` with top `M0` at `args`; the twin reads
    /// neither the ports nor the probe.
    fn program(items: Vec<Item>, args: Vec<Value>) -> Program {
        Program {
            items,
            top: "M0".to_owned(),
            args,
            ports: Ports {
                clocked: false,
                domains: Vec::new(),
                inputs: Vec::new(),
                outputs: Vec::new(),
            },
            probe: (int(0), Value::Int(BigInt::ZERO)),
            records: Vec::new(),
            contexts: Vec::new(),
        }
    }

    #[test]
    fn the_twin_unrolls_loops_and_selects_branches() {
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(8)),
            Stmt::Output("o0".to_owned(), uint(8)),
            mutable("v0", hname("i0")),
            Stmt::For(
                "j0".to_owned(),
                int(0),
                sname("P0"),
                vec![Stmt::Assign(
                    "v0".to_owned(),
                    hbin(
                        HBin::Addw,
                        hname("v0"),
                        hbin(HBin::Shl, hname("i0"), HExpr::Static(sname("j0"))),
                    ),
                )],
            ),
            Stmt::If(
                sname("P1"),
                vec![Stmt::Assign(
                    "v0".to_owned(),
                    hbin(HBin::Addw, hname("v0"), HExpr::Static(int(1))),
                )],
                Some(vec![Stmt::Assign("v0".to_owned(), hname("v0"))]),
            ),
            connect("o0", hname("v0")),
        ];
        let m0 = module("M0", &[("P0", STy::Nat), ("P1", STy::Bool)], false, body);
        let p = program(
            vec![m0],
            vec![Value::Int(BigInt::from(2)), Value::Bool(true)],
        );
        let t = twin(&p);
        assert_eq!(t.top, "M0_2_1b()");
        assert_eq!(
            t.text,
            "module M0_2_1b() domains() {\n    input i0: UInt[8];\n    output o0: UInt[8];\n    let mut v0 = i0;\n    {\n        v0 = (v0 +% (i0 << 0));\n    }\n    {\n        v0 = (v0 +% (i0 << 1));\n    }\n    {\n        v0 = (v0 +% 1);\n    }\n    o0 := v0;\n}\n"
        );
    }

    /// `M1()`: a combinational child with a `UInt[4]` input and output.
    fn m1() -> Item {
        module(
            "M1",
            &[],
            false,
            vec![
                Stmt::Input("i0".to_owned(), uint(4)),
                Stmt::Output("o0".to_owned(), uint(4)),
                connect("o0", hname("i0")),
            ],
        )
    }

    #[test]
    fn the_twin_renames_what_a_loop_declares() {
        let field = HExpr::Field("u0".to_owned(), "o0".to_owned());
        let looped = vec![
            Stmt::Reg("r0".to_owned(), uint(4), int(0)),
            Stmt::Instance("u0".to_owned(), "M1".to_owned(), Vec::new()),
            Stmt::Connect(Place::Field("u0".to_owned(), "i0".to_owned()), hname("i0")),
            connect("r0", hbin(HBin::Addw, hname("r0"), field)),
            Stmt::Assign("v0".to_owned(), hbin(HBin::Xor, hname("v0"), hname("r0"))),
        ];
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(4)),
            Stmt::Output("o0".to_owned(), uint(4)),
            mutable("v0", hname("i0")),
            Stmt::For("j0".to_owned(), int(-1), int(1), looped),
            connect("o0", hname("v0")),
        ];
        let p = program(vec![module("M0", &[], true, body), m1()], Vec::new());
        let t = twin(&p);
        assert_eq!(t.top, "M0()");
        let first = [
            "        reg r0_j0_1n: UInt[4] = 0;",
            "        instance u0_j0_1n = M1();",
            "        u0_j0_1n.i0 := i0;",
            "        r0_j0_1n := (r0_j0_1n +% u0_j0_1n.o0);",
            "        v0 = (v0 ^ r0_j0_1n);",
        ];
        let second = first.map(|l| l.replace("_j0_1n", "_j0_0"));
        let lines: Vec<&str> = t.text.lines().collect();
        let at = |l: &str| lines.iter().position(|x| *x == l);
        for (a, b) in first.iter().zip(&second) {
            assert!(at(a) < at(b) && at(a).is_some(), "{a} / {b} in\n{}", t.text);
        }
        assert!(t.text.contains("    let mut v0 = i0;\n"));
        assert!(t.text.contains("    o0 := v0;\n"));
        assert_eq!(t.text.matches("module M1() domains() {").count(), 1);
    }

    /// `f0` of the evaluator tests: `f0(x0, x1)` is `x1` at `x0 == 0`, else
    /// `f0(x0 - 1, x1 * 2) + 1`, so `f0(3, 1)` is 11.
    fn f0() -> Item {
        let step = sbin(
            SBin::Add,
            SExpr::Call(
                "f0".to_owned(),
                vec![
                    sbin(SBin::Sub, sname("x0"), int(1)),
                    sbin(SBin::Mul, sname("x1"), int(2)),
                ],
            ),
            int(1),
        );
        Item::ComptimeFn(ComptimeFn {
            name: "f0".to_owned(),
            params: vec![("x0".to_owned(), STy::Nat), ("x1".to_owned(), STy::Int)],
            ret: STy::Int,
            base: sname("x1"),
            step,
        })
    }

    #[test]
    fn the_twin_specializes_each_instantiation() {
        let m1 = module(
            "M1",
            &[("P0", STy::Nat)],
            false,
            vec![
                Stmt::Input("i0".to_owned(), Ty::UInt(sname("P0"))),
                Stmt::Output("o0".to_owned(), Ty::UInt(sname("P0"))),
                Stmt::Assert(sbin(SBin::Gt, sname("P0"), int(0)), "positive".to_owned()),
                connect("o0", hname("i0")),
            ],
        );
        let call = SExpr::Call("f0".to_owned(), vec![int(3), int(1)]);
        let instance =
            |u: &str, arg: SExpr| Stmt::Instance(u.to_owned(), "M1".to_owned(), vec![arg]);
        let m0 = module(
            "M0",
            &[],
            false,
            vec![
                Stmt::Output("o0".to_owned(), Ty::Bool),
                instance("u0", sbin(SBin::Sub, call, int(8))),
                instance("u1", int(4)),
                instance("u2", int(3)),
                connect("o0", HExpr::Static(SExpr::Bool(true))),
            ],
        );
        let consts = Item::Const {
            name: "C0".to_owned(),
            ty: STy::Nat,
            value: int(4),
        };
        let p = program(vec![consts, f0(), m0, m1], Vec::new());
        let t = twin(&p);
        assert_eq!(t.top, "M0()");
        assert_eq!(t.text.matches("module M1_3() domains() {").count(), 1);
        assert_eq!(t.text.matches("module M1_4() domains() {").count(), 1);
        let m1_3 = t.text.split("module M1_3()").nth(1).unwrap_or_default();
        let m1_3 = m1_3.split("\n}\n").next().unwrap_or_default();
        assert!(m1_3.contains("input i0: UInt[3];"), "{}", t.text);
        for l in [
            "instance u0 = M1_3();",
            "instance u1 = M1_4();",
            "instance u2 = M1_3();",
        ] {
            assert!(t.text.contains(l), "{l} in\n{}", t.text);
        }
        for word in ["comptime", "static_assert", "f0", "const"] {
            assert!(!t.text.contains(word), "{word} in\n{}", t.text);
        }
    }

    #[test]
    fn the_twin_calls_the_item_of_a_function_value() {
        use super::super::program::FnTy;
        let helper = Item::Helper {
            name: "h0".to_owned(),
            params: vec![("x0".to_owned(), uint(8).into())],
            mut_first: false,
            ret: uint(8).into(),
            body: vec![],
            result: hname("x0"),
        };
        let value = Item::HwFnValue {
            name: "F0".to_owned(),
            target: "h0".to_owned(),
            params: vec![uint(8)],
            ret: uint(8),
        };
        // `module M1(comptime P0: fn (Nat) -> Nat)` reads the value `P0`.
        let fn_ty = STy::Fn(Box::new(FnTy {
            params: vec![(false, STy::Nat)],
            ret: STy::Nat,
        }));
        let f0 = Item::ComptimeFn(ComptimeFn {
            name: "f0".to_owned(),
            params: vec![("x0".to_owned(), STy::Nat)],
            ret: STy::Nat,
            base: int(2),
            step: sname("x0"),
        });
        let m1 = module(
            "M1",
            &[("P0", fn_ty)],
            false,
            vec![
                Stmt::Input(
                    "i0".to_owned(),
                    Ty::UInt(SExpr::Call("P0".to_owned(), vec![int(0)])),
                ),
                Stmt::Output("o0".to_owned(), uint(8)),
                connect("o0", HExpr::Call("F0".to_owned(), vec![hname("i0")])),
            ],
        );
        let m0 = module(
            "M0",
            &[],
            false,
            vec![
                Stmt::Output("o0".to_owned(), uint(8)),
                Stmt::Input("i0".to_owned(), uint(2)),
                Stmt::Instance("u0".to_owned(), "M1".to_owned(), vec![sname("f0")]),
                Stmt::Connect(Place::Field("u0".to_owned(), "i0".to_owned()), hname("i0")),
                connect("o0", HExpr::Field("u0".to_owned(), "o0".to_owned())),
            ],
        );
        let t = twin(&program(vec![f0, helper, value, m0, m1], Vec::new()));
        assert_eq!(
            t.text,
            "fn h0(x0: UInt[8]) -> UInt[8] {\n    return x0;\n}\nmodule M0() domains() {\n    output o0: UInt[8];\n    input i0: UInt[2];\n    instance u0 = M1_f0();\n    u0.i0 := i0;\n    o0 := u0.o0;\n}\nmodule M1_f0() domains() {\n    input i0: UInt[2];\n    output o0: UInt[8];\n    o0 := h0(i0);\n}\n"
        );
        assert!(t.static_names().is_empty(), "{:?}", t.static_names());
    }

    /// A call of a helper that binds a register inlines the body: the
    /// data actual becomes a typed `let`, and the handle formal names the
    /// register. Two calls get two sets of names.
    #[test]
    fn the_twin_inlines_a_helper_that_binds_a_formal() {
        let helper = Item::Helper {
            name: "H0".to_owned(),
            params: vec![
                ("a0".to_owned(), FTy::Reg(uint(8))),
                ("x1".to_owned(), uint(8).into()),
            ],
            mut_first: false,
            ret: FTy::Unit,
            body: vec![
                Stmt::Let {
                    name: "l0".to_owned(),
                    mutable: false,
                    ty: None,
                    value: hbin(HBin::Addw, hname("a0"), hname("x1")),
                },
                connect("a0", hname("l0")),
            ],
            result: HExpr::Unit,
        };
        let call = |actual: HExpr| Stmt::Call("H0".to_owned(), vec![hname("r0"), actual]);
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(8)),
            Stmt::Output("o0".to_owned(), uint(8)),
            Stmt::Reg("r0".to_owned(), uint(8), int(0)),
            call(hname("i0")),
            connect("o0", hname("r0")),
        ];
        let m0 = module("M0", &[], true, body);
        let t = twin(&program(vec![helper, m0], Vec::new()));
        assert_eq!(
            t.text,
            "module M0() {\n    input i0: UInt[8];\n    output o0: UInt[8];\n    reg r0: UInt[8] = 0;\n    let x1_c1: UInt[8] = i0;\n    let l0_c1 = (r0 +% x1_c1);\n    r0 := l0_c1;\n    o0 := r0;\n}\n"
        );
        assert!(t.static_names().is_empty(), "{:?}", t.static_names());
    }

    /// A helper with a `Mem` formal and a data result inlines at the root
    /// of a `let`: the `let` gets the type of the result. A helper with an
    /// `Input` formal binds the port of the child.
    #[test]
    fn the_twin_inlines_a_memory_helper_and_an_input_binder() {
        let word = uint(8);
        let mem_helper = Item::Helper {
            name: "H0".to_owned(),
            params: vec![
                (
                    "a0".to_owned(),
                    FTy::Mem(word.clone(), SExpr::Int(BigInt::from(4), Radix::Dec)),
                ),
                ("x1".to_owned(), uint(2).into()),
            ],
            mut_first: false,
            ret: word.clone().into(),
            body: vec![
                Stmt::WritePort {
                    mem: "a0".to_owned(),
                    addr: Box::new(hname("x1")),
                    data: Box::new(HExpr::Make(word.clone(), int(7))),
                    en: Box::new(HExpr::Static(SExpr::Bool(true))),
                    receiver: false,
                },
                Stmt::Let {
                    name: "l0".to_owned(),
                    mutable: false,
                    ty: None,
                    value: HExpr::ReadPort {
                        mem: "a0".to_owned(),
                        addr: Box::new(hname("x1")),
                        en: Box::new(HExpr::Static(SExpr::Bool(true))),
                        receiver: true,
                    },
                },
            ],
            result: HExpr::Field("l0".to_owned(), "data".to_owned()),
        };
        let input_helper = Item::Helper {
            name: "H1".to_owned(),
            params: vec![
                ("a0".to_owned(), FTy::Input(uint(4))),
                ("x1".to_owned(), uint(4).into()),
            ],
            mut_first: false,
            ret: FTy::Unit,
            body: vec![connect("a0", hname("x1"))],
            result: HExpr::Unit,
        };
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(2)),
            Stmt::Output("o0".to_owned(), uint(8)),
            Stmt::Mem("n0".to_owned(), word.clone(), int(4)),
            Stmt::Let {
                name: "l0".to_owned(),
                mutable: false,
                ty: None,
                value: HExpr::Call("H0".to_owned(), vec![hname("n0"), hname("i0")]),
            },
            Stmt::Instance("u0".to_owned(), "M1".to_owned(), Vec::new()),
            Stmt::Call(
                "H1".to_owned(),
                vec![
                    HExpr::Field("u0".to_owned(), "i0".to_owned()),
                    HExpr::Make(uint(4), int(3)),
                ],
            ),
            connect("o0", hname("l0")),
        ];
        let m0 = module("M0", &[], true, body);
        let t = twin(&program(
            vec![mem_helper, input_helper, m0, m1()],
            Vec::new(),
        ));
        assert_eq!(
            t.text,
            "module M0() {\n    input i0: UInt[2];\n    output o0: UInt[8];\n    mem n0: [UInt[8]; 4];\n    let x1_c1: UInt[2] = i0;\n    write_port(n0, x1_c1, UInt[8](7), true);\n    let l0_c1 = n0.read_port(x1_c1, true);\n    let l0: UInt[8] = l0_c1.data;\n    instance u0 = M1();\n    let x1_c2: UInt[4] = UInt[4](3);\n    u0.i0 := x1_c2;\n    o0 := l0;\n}\nmodule M1() domains() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    o0 := i0;\n}\n"
        );
    }

    /// Helpers that return an array, a struct, and an instance of handles:
    /// the twin names the resource of each selection, so it has no
    /// container, and a `:=` through a selection binds the resource.
    #[test]
    fn the_twin_resolves_the_containers_of_a_declaring_helper() {
        let pair = Item::Struct(StructDef {
            name: "T0".to_owned(),
            params: Vec::new(),
            fields: vec![
                ("m0".to_owned(), FieldTy::Handle(FTy::Reg(uint(4)))),
                ("m1".to_owned(), FieldTy::Handle(FTy::Wire(uint(4)))),
            ],
        });
        let helper = |name: &str, ret: FTy, body: Vec<Stmt>, result: HExpr| Item::Helper {
            name: name.to_owned(),
            params: Vec::new(),
            mut_first: false,
            ret,
            body,
            result,
        };
        let reg = |n: &str| Stmt::Reg(n.to_owned(), uint(4), int(0));
        let array = helper(
            "H0",
            FTy::Array(Box::new(FTy::Reg(uint(4))), 2),
            vec![reg("r0"), reg("r1")],
            HExpr::Array(vec![hname("r0"), hname("r1")]),
        );
        let record = helper(
            "H1",
            FTy::Struct("T0".to_owned()),
            vec![reg("r2"), Stmt::Wire("w0".to_owned(), uint(4))],
            HExpr::Record("T0".to_owned(), vec![hname("r2"), hname("w0")]),
        );
        let instance = helper(
            "H2",
            FTy::Instance("M1".to_owned(), Vec::new()),
            vec![Stmt::Instance("u0".to_owned(), "M1".to_owned(), Vec::new())],
            hname("u0"),
        );
        let call = |name: &str, f: &str| Stmt::Let {
            name: name.to_owned(),
            mutable: false,
            ty: None,
            value: HExpr::Call(f.to_owned(), Vec::new()),
        };
        let element = HExpr::Index(Box::new(hname("a")), int(1));
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(4)),
            Stmt::Output("o0".to_owned(), uint(4)),
            call("a", "H0"),
            call("b", "H1"),
            call("c", "H2"),
            Stmt::Connect(Place::Path(element.clone()), hname("i0")),
            Stmt::Connect(Place::Field("b".to_owned(), "m0".to_owned()), hname("i0")),
            Stmt::Connect(Place::Field("b".to_owned(), "m1".to_owned()), hname("i0")),
            Stmt::Connect(Place::Field("c".to_owned(), "i0".to_owned()), hname("i0")),
            connect(
                "o0",
                hbin(
                    HBin::Addw,
                    hbin(
                        HBin::Addw,
                        HExpr::Read(Box::new(element)),
                        HExpr::Field("b".to_owned(), "m0".to_owned()),
                    ),
                    HExpr::Field("c".to_owned(), "o0".to_owned()),
                ),
            ),
        ];
        let m0 = module("M0", &[], true, body);
        let items = vec![pair, array, record, instance, m0, m1()];
        let t = twin(&program(items, Vec::new()));
        assert_eq!(
            t.text,
            "module M0() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    reg r0_c1: UInt[4] = 0;\n    reg r1_c1: UInt[4] = 0;\n    reg r2_c2: UInt[4] = 0;\n    wire w0_c2: UInt[4];\n    instance u0_c3 = M1();\n    r1_c1 := i0;\n    r2_c2 := i0;\n    w0_c2 := i0;\n    u0_c3.i0 := i0;\n    o0 := ((read(r1_c1) +% r2_c2) +% u0_c3.o0);\n}\nmodule M1() domains() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    o0 := i0;\n}\n"
        );
        assert!(t.static_names().is_empty(), "{:?}", t.static_names());
    }

    /// A local container of instances: the twin keeps no container, and the
    /// `:=` and the read through `l0.1` and `l0.0` name the instance in that
    /// slot.
    #[test]
    fn the_twin_selects_an_instance_from_a_local_container() {
        let instance = |n: &str| Stmt::Instance(n.to_owned(), "M1".to_owned(), Vec::new());
        let slot = |k| Box::new(HExpr::Select(Box::new(hname("l0")), k));
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(4)),
            Stmt::Output("o0".to_owned(), uint(4)),
            instance("u0"),
            instance("u1"),
            Stmt::Let {
                name: "l0".to_owned(),
                mutable: false,
                ty: None,
                value: HExpr::Tuple(vec![hname("u1"), hname("u0")]),
            },
            Stmt::Connect(
                Place::Path(HExpr::Member(slot(1), "i0".to_owned())),
                hname("i0"),
            ),
            Stmt::Connect(Place::Field("u1".to_owned(), "i0".to_owned()), hname("i0")),
            connect("o0", HExpr::Member(slot(0), "o0".to_owned())),
        ];
        let t = twin(&program(
            vec![module("M0", &[], true, body), m1()],
            Vec::new(),
        ));
        assert_eq!(
            t.text,
            "module M0() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    instance u0 = M1();\n    instance u1 = M1();\n    u0.i0 := i0;\n    u1.i0 := i0;\n    o0 := u1.o0;\n}\nmodule M1() domains() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    o0 := i0;\n}\n"
        );
    }

    /// A group: the loop that pushes declarations runs without blocks, so
    /// the call after it binds the resources of the iterations. The bound
    /// `len(a0)` of the helper is the number of pushes.
    #[test]
    fn the_twin_unrolls_a_list_of_handles_and_its_helper() {
        let helper = Item::Helper {
            name: "H0".to_owned(),
            params: vec![
                ("a0".to_owned(), FTy::List(Box::new(FTy::Reg(uint(4))))),
                ("x1".to_owned(), uint(4).into()),
            ],
            mut_first: false,
            ret: FTy::Unit,
            body: vec![Stmt::For(
                "j0".to_owned(),
                int(0),
                SExpr::Len(Box::new(sname("a0"))),
                vec![Stmt::Connect(
                    Place::Path(HExpr::Index(Box::new(hname("a0")), sname("j0"))),
                    hbin(HBin::Xor, hname("x1"), HExpr::Make(uint(4), sname("j0"))),
                )],
            )],
            result: HExpr::Unit,
        };
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(4)),
            Stmt::Output("o0".to_owned(), uint(4)),
            Stmt::HList("G0".to_owned(), FTy::Reg(uint(4))),
            Stmt::For(
                "j1".to_owned(),
                int(0),
                int(2),
                vec![
                    Stmt::Reg("r0".to_owned(), uint(4), int(0)),
                    Stmt::HPush("G0".to_owned(), hname("r0")),
                ],
            ),
            Stmt::Call("H0".to_owned(), vec![hname("G0"), hname("i0")]),
            connect("o0", HExpr::Index(Box::new(hname("G0")), int(1))),
        ];
        let t = twin(&program(
            vec![helper, module("M0", &[], true, body)],
            Vec::new(),
        ));
        assert_eq!(
            t.text,
            "module M0() {\n    input i0: UInt[4];\n    output o0: UInt[4];\n    reg r0_j1_0: UInt[4] = 0;\n    reg r0_j1_1: UInt[4] = 0;\n    let x1_c1: UInt[4] = i0;\n    {\n        r0_j1_0 := (x1_c1 ^ UInt[4](0));\n    }\n    {\n        r0_j1_1 := (x1_c1 ^ UInt[4](1));\n    }\n    o0 := r0_j1_1;\n}\n"
        );
        assert!(t.static_names().is_empty(), "{:?}", t.static_names());
    }

    #[test]
    fn a_static_fault_leaves_a_static_name() {
        let fault = sbin(SBin::Div, int(1), int(0));
        let body = vec![
            Stmt::Output("o0".to_owned(), uint(4)),
            Stmt::StaticLet("s0".to_owned(), STy::Int, fault),
            connect("o0", HExpr::Static(sname("s0"))),
        ];
        let p = program(vec![module("M0", &[], false, body)], Vec::new());
        assert_eq!(twin(&p).static_names(), vec!["s0", "s0"]);
        let clean = program(vec![m1()], Vec::new());
        let clean = Program {
            top: "M1".to_owned(),
            ..clean
        };
        assert!(twin(&clean).static_names().is_empty());
    }

    /// The bindings of one twin module.
    #[derive(Default)]
    struct Bindings {
        /// Registers, wires, and outputs by name, with whether a wire.
        targets: BTreeMap<String, bool>,
        assigned: BTreeMap<String, u32>,
        /// The instances, with their modules.
        children: BTreeMap<String, String>,
        ports: BTreeMap<(String, String), u32>,
        /// The memories, with their write and read ports.
        mems: BTreeMap<String, (u32, u32)>,
        declared: Vec<String>,
        /// The wires that read themselves.
        loops: Vec<String>,
    }

    fn read_names(e: &HExpr, out: &mut BTreeSet<String>) {
        match e {
            HExpr::Name(n) | HExpr::Field(n, _) => {
                out.insert(n.clone());
            }
            HExpr::Static(_)
            | HExpr::Make(..)
            | HExpr::Unit
            | HExpr::Entry(..)
            | HExpr::ChildEntry(..) => {}
            HExpr::Unary(_, a)
            | HExpr::Resize(_, a)
            | HExpr::Reinterpret(_, a)
            | HExpr::Index(a, _)
            | HExpr::Select(a, _)
            | HExpr::Member(a, _)
            | HExpr::Read(a) => read_names(a, out),
            HExpr::FieldOf(..) => panic!("a twin has no @field"),
            HExpr::Binary(_, a, b) => {
                read_names(a, out);
                read_names(b, out);
            }
            HExpr::If(c, a, b) => {
                for x in [c, a, b] {
                    read_names(x, out);
                }
            }
            HExpr::Call(_, xs)
            | HExpr::Ctor(_, _, xs)
            | HExpr::Tuple(xs)
            | HExpr::Array(xs)
            | HExpr::Record(_, xs) => {
                for x in xs {
                    read_names(x, out);
                }
            }
            HExpr::Receiver(r, _, xs) => {
                read_names(r, out);
                for x in xs {
                    read_names(x, out);
                }
            }
            HExpr::Match(m) => {
                read_names(&m.scrutinee, out);
                for (_, a) in &m.arms {
                    read_names(a, out);
                }
            }
            HExpr::ReadPort { mem, addr, en, .. } => {
                out.insert(mem.clone());
                read_names(addr, out);
                read_names(en, out);
            }
        }
    }

    fn collect(body: &[Stmt], b: &mut Bindings) {
        for s in body {
            match s {
                Stmt::Output(n, _) | Stmt::Reg(n, ..) => {
                    b.targets.insert(n.clone(), false);
                    b.declared.push(n.clone());
                }
                // An empty entry is the only port that is a `Port` in a twin.
                Stmt::Port(p) if p.output => {
                    b.targets.insert(p.name.clone(), false);
                    b.declared.push(p.name.clone());
                }
                Stmt::Port(p) => b.declared.push(p.name.clone()),
                Stmt::Input(n, _) => b.declared.push(n.clone()),
                Stmt::Wire(n, _) => {
                    b.targets.insert(n.clone(), true);
                    b.declared.push(n.clone());
                }
                Stmt::Instance(u, m, _) => {
                    b.children.insert(u.clone(), m.clone());
                    b.declared.push(u.clone());
                }
                Stmt::Mem(n, ..) => {
                    b.mems.insert(n.clone(), (0, 0));
                    b.declared.push(n.clone());
                }
                Stmt::WritePort { mem, .. } => {
                    b.mems.entry(mem.clone()).or_default().0 += 1;
                }
                Stmt::Let { name, value, .. } => {
                    b.declared.push(name.clone());
                    if let HExpr::ReadPort { mem, .. } = value {
                        b.mems.entry(mem.clone()).or_default().1 += 1;
                    }
                }
                Stmt::Connect(place, value) => match place {
                    Place::Name(n) => {
                        *b.assigned.entry(n.clone()).or_default() += 1;
                        let mut read = BTreeSet::new();
                        read_names(value, &mut read);
                        if b.targets.get(n) == Some(&true) && read.contains(n) {
                            b.loops.push(n.clone());
                        }
                    }
                    Place::Field(u, p) => {
                        *b.ports.entry((u.clone(), p.clone())).or_default() += 1;
                    }
                    Place::Path(_) => panic!("a twin has a container of handles"),
                    Place::Entry(..) | Place::ChildEntry(..) => panic!("a twin has no entry"),
                },
                Stmt::Block(inner) => collect(inner, b),
                _ => {}
            }
        }
    }

    /// Each resource of a twin has one binding: a register, a wire, and an
    /// output one `:=`; a child input one `:=`; a memory one `write_port` and
    /// one `read_port`. No name has two declarations, and no wire reads
    /// itself. The twin has no list and no handle formal, so a count here
    /// tests the inlining of the helpers on its own.
    #[test]
    fn the_twin_binds_each_resource_once() {
        let mut runner = TestRunner::deterministic();
        let mut resources = 0;
        for _ in 0..256 {
            let p = typed().new_tree(&mut runner).unwrap().current().unwrap();
            let (items, _) = twin_items(&p);
            let inputs: BTreeMap<&str, Vec<&str>> = items
                .iter()
                .filter_map(|item| match item {
                    Item::Module { name, body, .. } => Some((
                        name.as_str(),
                        body.iter()
                            .filter_map(|s| match s {
                                Stmt::Input(n, _) => Some(n.as_str()),
                                Stmt::Port(p) if !p.output => Some(p.name.as_str()),
                                _ => None,
                            })
                            .collect(),
                    )),
                    _ => None,
                })
                .collect();
            for item in &items {
                let Item::Module { name, body, .. } = item else {
                    continue;
                };
                let mut b = Bindings::default();
                collect(body, &mut b);
                let text = render_items(&items);
                let unique: BTreeSet<&String> = b.declared.iter().collect();
                assert_eq!(
                    unique.len(),
                    b.declared.len(),
                    "{name}: a name twice\n{text}"
                );
                for t in b.targets.keys() {
                    resources += 1;
                    assert_eq!(b.assigned.get(t), Some(&1), "{name}: {t}\n{text}");
                }
                for (u, m) in &b.children {
                    for port in inputs.get(m.as_str()).into_iter().flatten() {
                        resources += 1;
                        let key = (u.clone(), (*port).to_owned());
                        assert_eq!(b.ports.get(&key), Some(&1), "{name}: {u}.{port}\n{text}");
                    }
                }
                for (n, ports) in &b.mems {
                    resources += 1;
                    assert_eq!(*ports, (1, 1), "{name}: {n}\n{text}");
                }
                assert!(b.loops.is_empty(), "{name}: {:?}\n{text}", b.loops);
            }
        }
        assert!(resources > 1000, "{resources}");
    }

    fn port(output: bool, name: &str, key: Option<SExpr>, public: Option<SExpr>, ty: PTy) -> Stmt {
        Stmt::Port(Port {
            output,
            name: name.to_owned(),
            key,
            public,
            ty,
        })
    }

    fn string(s: &str) -> SExpr {
        SExpr::Str(s.to_owned())
    }

    /// The key `j * 8 + 2` of the loop binder `j0`: the keys 2 and 10.
    fn key(j: &str) -> SExpr {
        sbin(SBin::Add, sbin(SBin::Mul, sname(j), int(8)), int(2))
    }

    /// A top with the entries 2 and 10 of two families from a loop, an
    /// empty entry, a `PortKey` that joins the family `a0`, and a key that
    /// is a core keyword.
    fn families() -> Program {
        let body = vec![
            Stmt::For(
                "j0".to_owned(),
                int(0),
                int(2),
                vec![
                    port(false, "a0", Some(key("j0")), None, PTy::Data(uint(4))),
                    port(true, "z0", Some(key("j0")), None, PTy::Data(uint(4))),
                    Stmt::Connect(
                        Place::Entry("z0".to_owned(), key("j0")),
                        HExpr::Entry("a0".to_owned(), key("j0")),
                    ),
                ],
            ),
            port(false, "a0", Some(int(3)), None, PTy::Unit),
            port(false, "y0", None, Some(string("add")), PTy::Data(uint(4))),
            port(
                false,
                "y1",
                None,
                Some(SExpr::PortKey(
                    Box::new(string("a0")),
                    true,
                    Box::new(int(5)),
                )),
                PTy::Data(Ty::Bool),
            ),
            Stmt::Output("o0".to_owned(), uint(4)),
            connect(
                "o0",
                hbin(
                    HBin::Addw,
                    hname("y0"),
                    HExpr::Entry("a0".to_owned(), int(2)),
                ),
            ),
        ];
        program(vec![module("M0", &[], false, body)], Vec::new())
    }

    #[test]
    fn the_twin_writes_entries_as_scalar_ports_at_the_start() {
        let t = twin(&families());
        assert_eq!(
            t.text,
            "module M0() domains() {\n    input a0_2: UInt[4];\n    output z0_2: UInt[4];\n    input a0_10: UInt[4];\n    output z0_10: UInt[4];\n    input a0_3: ();\n    input add: UInt[4];\n    input a0_5: Bool;\n    z0_2 := a0_2;\n    z0_10 := a0_10;\n    output o0: UInt[4];\n    o0 := (add +% a0_2);\n}\n"
        );
        assert!(t.static_names().is_empty(), "{:?}", t.static_names());
    }

    #[test]
    fn the_ports_follow_the_layout_of_the_public_names() {
        let p = families();
        let (items, args) = (&p.items, &p.args);
        let Ok(ports) = ports(items, "M0", args) else {
            panic!("the ports fault");
        };
        assert_eq!(
            ports.inputs,
            vec![
                ("a0[2]".to_owned(), Scalar::UInt(4)),
                ("a0[5]".to_owned(), Scalar::Bool),
                ("a0[10]".to_owned(), Scalar::UInt(4)),
                ("add".to_owned(), Scalar::UInt(4)),
            ]
        );
        assert_eq!(
            ports.outputs,
            vec![
                ("o0".to_owned(), Scalar::UInt(4)),
                ("z0[2]".to_owned(), Scalar::UInt(4)),
                ("z0[10]".to_owned(), Scalar::UInt(4)),
            ]
        );
    }

    /// The keys 2 and 10 sort as numbers in the program and as text in the
    /// twin, so the maps reorder the entries.
    #[test]
    fn the_vector_maps_reorder_the_entries_of_the_twin() {
        let t = twin(&families());
        assert_eq!(
            t.input_line("in=(a0[2] 1 a0[5] true a0[10] 3 add 4)")
                .as_deref(),
            Ok("in=(a0_10 3 a0_2 1 a0_5 true add 4)")
        );
        assert_eq!(
            t.output_line("out=(o0 7 z0_10 3 z0_2 1)").as_deref(),
            Ok("out=(o0 7 z0[2] 1 z0[10] 3)")
        );
        assert!(t.input_line("in=(a0_2 1 a0_5 true a0_10 3 add 4)").is_err());
        assert!(t.input_line("in=(a0[2] 1 a0[5] true a0[10] 3)").is_err());
        assert!(t.output_line("out=(o0 7 z0[2] 1 z0[10] 3)").is_err());
        // The empty entry has no leaf, so no entry in a line.
        assert!(
            t.input_line("in=(a0[2] 1 a0[3] 0 a0[5] true a0[10] 3 add 4)")
                .is_err()
        );
    }

    /// An entry of an enum type has two leaves, the tag and the payload.
    /// They stay together, in this order, and the entries `a0[10]` and
    /// `a0[2]` swap places between the layouts.
    #[test]
    fn the_vector_maps_keep_the_leaves_of_an_enum_entry_together() {
        use super::super::program::Variant;
        use num_bigint::BigUint;
        let def = EnumDef {
            name: "E0".to_owned(),
            tag_width: 1,
            variants: vec![
                Variant {
                    name: "V0".to_owned(),
                    tag: BigUint::from(0u8),
                    payload: vec![Scalar::UInt(4)],
                },
                Variant {
                    name: "V1".to_owned(),
                    tag: BigUint::from(1u8),
                    payload: vec![],
                },
            ],
        };
        let e0 = || Ty::Enum("E0".to_owned());
        let body = vec![
            port(false, "a0", Some(int(10)), None, PTy::Data(e0())),
            port(false, "a0", Some(int(2)), None, PTy::Data(e0())),
            Stmt::Output("o0".to_owned(), uint(4)),
            connect("o0", HExpr::Make(uint(4), int(0))),
        ];
        let p = program(
            vec![Item::Enum(def), module("M0", &[], false, body)],
            Vec::new(),
        );
        let t = twin(&p);
        let Ok(listed) = ports(&p.items, "M0", &p.args) else {
            panic!("the ports fault");
        };
        let names: Vec<&str> = listed.inputs.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(
            names,
            ["a0[2].tag", "a0[2].payload", "a0[10].tag", "a0[10].payload"]
        );
        assert_eq!(
            t.input_line("in=(a0[2].tag 1 a0[2].payload 2 a0[10].tag 3 a0[10].payload 4)")
                .as_deref(),
            Ok("in=(a0_10.tag 3 a0_10.payload 4 a0_2.tag 1 a0_2.payload 2)")
        );
    }

    /// `fn H0(comptime x0: String) -> UInt[4]` declares `input y0 as x0`, and
    /// `fn H1(comptime x0: Nat) -> UInt[4]` declares `input a1[x0]` and reads
    /// the entry of the call before.
    fn port_helpers() -> Vec<Item> {
        let h0 = Item::Helper {
            name: "H0".to_owned(),
            params: vec![("x0".to_owned(), FTy::Static(STy::Str))],
            mut_first: false,
            ret: FTy::Data(uint(4)),
            body: vec![port(
                false,
                "y0",
                None,
                Some(sname("x0")),
                PTy::Data(uint(4)),
            )],
            result: hname("y0"),
        };
        let entry = |k: SExpr| HExpr::Entry("a1".to_owned(), k);
        let before = entry(sbin(SBin::Sub, sname("x0"), int(1)));
        let result = HExpr::If(
            Box::new(HExpr::Static(sbin(SBin::Eq, sname("x0"), int(0)))),
            Box::new(entry(int(0))),
            Box::new(hbin(HBin::Addw, entry(sname("x0")), before)),
        );
        let h1 = Item::Helper {
            name: "H1".to_owned(),
            params: vec![("x0".to_owned(), FTy::Static(STy::Nat))],
            mut_first: false,
            ret: FTy::Data(uint(4)),
            body: vec![port(
                false,
                "a1",
                Some(sname("x0")),
                None,
                PTy::Data(uint(4)),
            )],
            result,
        };
        vec![h0, h1]
    }

    #[test]
    fn the_twin_inlines_a_helper_that_declares_a_port() {
        let call = |f: &str, arg: SExpr| HExpr::Call(f.to_owned(), vec![HExpr::Static(arg)]);
        let let_ = |name: &str, value: HExpr| Stmt::Let {
            name: name.to_owned(),
            mutable: false,
            ty: None,
            value,
        };
        let name = sbin(SBin::Add, string("c"), SExpr::StrOf(Box::new(sname("j0"))));
        let body = vec![
            let_("l0", call("H1", int(0))),
            let_("l1", call("H1", int(1))),
            Stmt::For(
                "j0".to_owned(),
                int(0),
                int(2),
                vec![let_("l2", call("H0", name))],
            ),
            Stmt::Output("o0".to_owned(), uint(4)),
            connect("o0", hbin(HBin::Addw, hname("l1"), hname("l0"))),
        ];
        let items = port_helpers()
            .into_iter()
            .chain([module("M0", &[], false, body)])
            .collect();
        let p = program(items, Vec::new());
        let t = twin(&p);
        assert_eq!(
            t.text,
            "module M0() domains() {\n    input a1_0: UInt[4];\n    input a1_1: UInt[4];\n    input c0: UInt[4];\n    input c1: UInt[4];\n    let l0: UInt[4] = a1_0;\n    let l1: UInt[4] = (a1_1 +% a1_0);\n    {\n        let l2_j0_0: UInt[4] = c0;\n    }\n    {\n        let l2_j0_1: UInt[4] = c1;\n    }\n    output o0: UInt[4];\n    o0 := (l1 +% l0);\n}\n"
        );
    }

    #[test]
    fn a_block_that_declares_a_port_keeps_its_statements_in_the_module() {
        let name = sbin(SBin::Add, string("c"), SExpr::StrOf(Box::new(sname("j0"))));
        let body = vec![
            Stmt::For(
                "j0".to_owned(),
                int(0),
                int(2),
                vec![
                    port(false, "y0", None, Some(name), PTy::Data(uint(4))),
                    mutable("v0", hname("y0")),
                ],
            ),
            Stmt::If(
                SExpr::Bool(true),
                vec![port(false, "a0", Some(int(1)), None, PTy::Data(uint(4)))],
                Some(vec![port(
                    false,
                    "a0",
                    Some(int(7)),
                    None,
                    PTy::Data(uint(4)),
                )]),
            ),
            Stmt::If(
                SExpr::Bool(false),
                vec![port(false, "a2", Some(int(1)), None, PTy::Data(uint(4)))],
                None,
            ),
            Stmt::Output("o0".to_owned(), uint(4)),
            connect("o0", HExpr::Entry("a0".to_owned(), int(1))),
        ];
        let p = program(vec![module("M0", &[], false, body)], Vec::new());
        assert_eq!(
            twin(&p).text,
            "module M0() domains() {\n    input c0: UInt[4];\n    input c1: UInt[4];\n    input a0_1: UInt[4];\n    let mut v0_j0_0 = c0;\n    let mut v0_j0_1 = c1;\n    output o0: UInt[4];\n    o0 := a0_1;\n}\n"
        );
    }

    /// The pairs `name value` of a line `kind=(...)`, without the reset.
    fn entries(line: &str) -> Vec<(String, String)> {
        let inner = line
            .split_once("=(")
            .and_then(|(_, rest)| rest.strip_suffix(')'))
            .unwrap_or_default();
        let words: Vec<&str> = inner.split_whitespace().collect();
        words
            .chunks(2)
            .filter(|w| w.first() != Some(&"clock$0rst"))
            .map(|w| (w[0].to_owned(), w[1].to_owned()))
            .collect()
    }

    /// For each typed program, the names of the mapped input line are the
    /// inputs of the twin in the byte order of its names, each value stays
    /// with its port, and the mapped output line has the names and the order
    /// of the ports of the program.
    #[test]
    fn the_vector_maps_order_the_lines_by_the_layouts() {
        let mut runner = TestRunner::deterministic();
        for _ in 0..256 {
            let p = typed().new_tree(&mut runner).unwrap().current().unwrap();
            let t = twin(&p);
            let ports = p.ports();
            let line = {
                let reset = ports.clocked.then(|| "clock$0rst false".to_owned());
                let values = ports
                    .inputs
                    .iter()
                    .enumerate()
                    .map(|(i, (n, _))| format!("{n} {i}"));
                let all: Vec<String> = reset.into_iter().chain(values).collect();
                format!("in=({})", all.join(" "))
            };
            let mapped = t.input_line(&line).unwrap();
            assert_eq!(mapped.starts_with("in=(clock$0rst false"), ports.clocked);
            // The twin sorts its scalar ports by the bytes of their names,
            // the leaves of one port in packing order.
            let sorted = |output: bool| {
                let mut names: Vec<&TwinPort> =
                    t.ports.iter().filter(|p| p.output == output).collect();
                names.sort_by(|a, b| a.name.cmp(&b.name));
                names
                    .into_iter()
                    .flat_map(|p| {
                        p.leaves.iter().map(|(sfx, _)| {
                            (format!("{}{sfx}", p.public), format!("{}{sfx}", p.name))
                        })
                    })
                    .collect::<Vec<_>>()
            };
            // Each value stays with its port: it is the place of the leaf
            // in the program line.
            let want: Vec<(String, String)> = sorted(false)
                .into_iter()
                .map(|(program, twin)| {
                    let at = ports.inputs.iter().position(|(n, _)| *n == program);
                    (twin, at.unwrap().to_string())
                })
                .collect();
            assert_eq!(entries(&mapped), want, "{line}");
            // The outputs go back to the layout of the program.
            let twin_out = sorted(true);
            let out = format!(
                "out=({})",
                twin_out
                    .iter()
                    .enumerate()
                    .map(|(i, (_, twin))| format!("{twin} {i}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            let back = entries(&t.output_line(&out).unwrap());
            let names: Vec<&str> = back.iter().map(|e| e.0.as_str()).collect();
            let program: Vec<&str> = ports.outputs.iter().map(|(n, _)| n.as_str()).collect();
            assert_eq!(names, program, "{out}");
            for (name, value) in &back {
                let at = twin_out.iter().position(|(program, _)| program == name);
                assert_eq!(value, &at.unwrap().to_string());
            }
        }
    }

    #[test]
    fn a_vector_map_refuses_a_name_that_the_ports_do_not_match() {
        let body = vec![
            Stmt::Input("i0".to_owned(), uint(4)),
            Stmt::Output("o0".to_owned(), uint(4)),
            connect("o0", hname("i0")),
        ];
        let p = program(vec![module("M0", &[], false, body)], Vec::new());
        let t = twin(&p);
        assert_eq!(t.input_line("in=(i0 3)").as_deref(), Ok("in=(i0 3)"));
        assert!(
            t.input_line("in=()")
                .unwrap_err()
                .to_string()
                .contains("`i0` is missing")
        );
        assert!(
            t.input_line("in=(i0 3 i1 4)")
                .unwrap_err()
                .to_string()
                .contains("`i1`")
        );
        assert!(
            t.input_line("in=(i0 3 i0 4)")
                .unwrap_err()
                .to_string()
                .contains("twice")
        );
        assert!(t.input_line("out=(i0 3)").is_err());
        assert!(t.output_line("out=(o0)").is_err());
        assert_eq!(t.output_line("out=(o0 3)").as_deref(), Ok("out=(o0 3)"));
    }

    /// The names of the ports of a twin module, and the targets of its `:=`,
    /// also in a nested block.
    fn ports_and_targets(body: &[Stmt], ports: &mut Vec<String>, targets: &mut Vec<String>) {
        for s in body {
            match s {
                Stmt::Input(n, _) | Stmt::Output(n, _) => ports.push(n.clone()),
                Stmt::Port(p) => ports.push(p.name.clone()),
                Stmt::Connect(Place::Name(n), _) => targets.push(n.clone()),
                Stmt::Block(inner) => ports_and_targets(inner, ports, targets),
                _ => {}
            }
        }
    }

    /// A walk of the twin finds no port name twice, and one `:=` for each
    /// output: the public names of a module are distinct, and the entry
    /// `req_3` has no other name.
    #[test]
    fn public_names_are_unique() {
        let mut runner = TestRunner::deterministic();
        let mut keyed = 0;
        for _ in 0..256 {
            let p = typed().new_tree(&mut runner).unwrap().current().unwrap();
            let (items, _) = twin_items(&p);
            for item in &items {
                let Item::Module { name, body, .. } = item else {
                    continue;
                };
                let (mut ports, mut targets) = (Vec::new(), Vec::new());
                ports_and_targets(body, &mut ports, &mut targets);
                let unique: BTreeSet<&String> = ports.iter().collect();
                assert_eq!(unique.len(), ports.len(), "{name}: {ports:?}");
                keyed += ports
                    .iter()
                    .filter(|n| n.contains('_') || n.starts_with('c'))
                    .count();
                for out in body.iter().filter_map(|s| match s {
                    Stmt::Output(n, _) => Some(n),
                    Stmt::Port(p) if p.output => Some(&p.name),
                    _ => None,
                }) {
                    let bound = targets.iter().filter(|t| *t == out).count();
                    assert_eq!(bound, 1, "{name}: {out}");
                }
            }
        }
        assert!(keyed > 100, "{keyed} entries and keyed ports");
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn twins_have_no_comptime_constructs(p in typed()) {
            let p = p.map_err(|e| TestCaseError::fail(e.to_string()))?;
            let t = twin(&p);
            for word in ["comptime", "const ", "static_assert", "error(", "match"] {
                prop_assert!(!t.text.contains(word), "{} in\n{}", word, t.text);
            }
            let lexed = syntax::lex(&t.text, 4096);
            prop_assert!(lexed.errors.is_empty(), "{:?}", lexed.errors);
            prop_assert!(t.top.ends_with("()"), "{}", t.top);
            let names = t.static_names();
            prop_assert!(names.is_empty(), "{:?} in\n{}", names, t.text);
        }
    }
}
