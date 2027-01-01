// SPDX-License-Identifier: Apache-2.0
//! `match` expressions on static scrutinees.
//!
//! The arms cover every value by construction, so the static evaluator has
//! no coverage check (ADR 0018). For a scrutinee of `W` bits (`Bool`: one
//! bit; `Int`: unbounded), `_` is the last arm exactly when the other arms
//! cover fewer than `2^W` values. The literals of the arms are distinct
//! and fit. An enum scrutinee lists each variant at most once, and in
//! shuffled order. A binder of a static `match` is `B<n>`; the twin folds
//! the whole `match` to a literal, so no binder remains.

use super::stat::{Kind, Reach, int};
use super::{Builder, Lane, MATCH_ODDS, NESTING};
use crate::program::{EnumDef, Match, Pattern, Radix, SExpr, STy, Scalar, Variant};
use num_bigint::BigInt;

/// The most literal arms of a match on an integer.
pub(super) const ARMS: u32 = 4;

/// The odds that an arm joins the list of patterns of the arm before it.
/// Each program with a list leaves the counted set of the keep-text tests
/// (floor 40% of 256), so lists stay rare here; `typed_lists` tests them at
/// high odds.
const LIST_ODDS: u32 = 16;

/// The list odds of `typed_lists`.
const LISTED_ODDS: u32 = 2;

impl Builder {
    /// A static `match` of `kind` in place of an expression, in one draw of
    /// `MATCH_ODDS` of the side tape, if `depth` allows an arm one level
    /// below.
    pub(super) fn static_match_gate(
        &mut self,
        kind: Kind,
        depth: u32,
        r: Reach<'_>,
    ) -> Option<SExpr> {
        if depth == 0
            || self.match_level >= NESTING
            || self.side_below(self.match_odds(MATCH_ODDS)) != 1
        {
            return None;
        }
        self.on_side(|b| {
            let m = b.in_match(|b| b.static_match(kind, depth - 1, r));
            #[cfg(test)]
            if let Some(SExpr::Match(x)) = &m {
                b.tally(x, false);
            }
            m
        })
    }

    /// Builds the arms of a match one level deeper. A match inside an arm
    /// counts as nested only if it is built.
    pub(super) fn in_match<T>(
        &mut self,
        build: impl FnOnce(&mut Builder) -> Option<T>,
    ) -> Option<T> {
        let nested = self.match_level > 0;
        self.match_level += 1;
        #[cfg(test)]
        {
            self.stats.max_level = self.stats.max_level.max(self.match_level);
        }
        let m = build(self);
        self.match_level -= 1;
        if m.is_some() && nested {
            note!(self, nested_matches);
        }
        m
    }

    /// Counts the forms of a built match for the coverage tests.
    #[cfg(test)]
    pub(super) fn tally<S, E>(&mut self, m: &Match<S, E>, hardware: bool) {
        let variants = m
            .arms
            .iter()
            .filter(|(p, _)| matches!(p, Pattern::Variant(..)))
            .count();
        let binders: usize = m
            .arms
            .iter()
            .map(|(p, _)| match p {
                Pattern::Variant(_, _, bs) => bs.iter().flatten().count(),
                _ => 0,
            })
            .sum();
        let complete = !m.arms.iter().any(|(p, _)| *p == Pattern::Wild);
        let s = &mut self.stats;
        s.max_arms = s.max_arms.max(m.arms.len());
        let (all, enums, bound, whole) = if hardware {
            (
                &mut s.hw_matches,
                &mut s.hw_enum_matches,
                &mut s.hw_binders,
                &mut s.hw_complete_matches,
            )
        } else {
            (
                &mut s.static_matches,
                &mut s.static_enum_matches,
                &mut s.static_binders,
                &mut s.complete_matches,
            )
        };
        *all += 1;
        *enums += u32::from(variants > 0);
        *bound += u32::from(binders > 0);
        *whole += u32::from(complete);
    }

    /// Joins some neighbor arms into one arm with a list of patterns (ADR
    /// 0054). The joined arm keeps the value of its first arm, so each value
    /// still has one arm. A list holds no `_` and no binder.
    /// With many lists, a variant pattern whose binders its arm value `text`
    /// does not read joins with `_` for each binder. Choice 0 of the draw, also
    /// on an exhausted tape, is no join, so a program without a list keeps its
    /// text.
    pub(super) fn join_lists<E>(
        &mut self,
        arms: Vec<(Pattern, E)>,
        text: impl Fn(&E) -> String,
    ) -> Vec<(Pattern, E)> {
        let many = self.many_lists;
        if !self.lists_on() {
            return arms;
        }
        let odds = if many { LISTED_ODDS } else { LIST_ODDS };
        let free = |p: &Pattern, e: &E| match p {
            Pattern::Variant(x, v, bs)
                if many && bs.iter().flatten().all(|b| !text(e).contains(b)) =>
            {
                Pattern::Variant(x.clone(), v.clone(), vec![None; bs.len()])
            }
            p => p.clone(),
        };
        let mut out: Vec<(Pattern, E)> = Vec::with_capacity(arms.len());
        for (p, e) in arms {
            let joins = free(&p, &e).listable()
                && out
                    .last()
                    .is_some_and(|(q, f)| free(q, f).listable() || matches!(q, Pattern::List(_)))
                && self.isolated(Lane::List, |b| b.tape.below(odds) == 1);
            match out.last_mut() {
                Some((q, f)) if joins => {
                    let first = free(q, f);
                    *q = first.join(free(&p, &e));
                }
                _ => out.push((p, e)),
            }
        }
        out
    }

    /// Whether the builder draws lists; a test turns them off.
    #[cfg(test)]
    fn lists_on(&self) -> bool {
        !self.lists_off
    }

    #[cfg(not(test))]
    #[allow(clippy::unused_self)]
    fn lists_on(&self) -> bool {
        true
    }

    /// The odds of a match: a match inside an arm is three times as likely.
    pub(super) fn match_odds(&self, odds: u32) -> u32 {
        if self.match_level > 0 { odds / 3 } else { odds }
    }

    /// The names of `r` that hold an enum value.
    fn enum_statics(r: Reach<'_>) -> Vec<(String, EnumDef)> {
        r.names
            .iter()
            .filter_map(|(n, t)| match t {
                STy::Enum(d) => Some((n.clone(), (**d).clone())),
                _ => None,
            })
            .collect()
    }

    /// The caller is on the side tape.
    fn static_match(&mut self, kind: Kind, d: u32, r: Reach<'_>) -> Option<SExpr> {
        match self.tape.below(5) {
            0 | 1 => Some(self.int_match(kind, d, r)),
            2 => Some(self.bool_match(kind, d, r)),
            _ => {
                let defs = Builder::enum_statics(r);
                let (scrutinee, def) = if !defs.is_empty() && self.tape.flag() {
                    let (n, def) = defs.get(self.tape.index(defs.len()))?;
                    (SExpr::Name(n.clone()), def.clone())
                } else {
                    let def = self.pick_enum()?;
                    (self.enum_value(&def, r), def)
                };
                Some(self.enum_match(scrutinee, &def, kind, d, r))
            }
        }
    }

    fn int_match(&mut self, kind: Kind, d: u32, r: Reach<'_>) -> SExpr {
        let mut scrutinee = self.sexpr(Kind::Int, d, r);
        let mut values: Vec<i64> = (-4..=9).collect();
        for i in (1..values.len()).rev() {
            let j = self.tape.index(i + 1);
            values.swap(i, j);
        }
        let count = self.tape.below(ARMS + 1) as usize;
        let arms: Vec<(Pattern, SExpr)> = values
            .into_iter()
            .take(count)
            .map(|v| (self.int_pattern(v), self.sexpr(kind, d, r)))
            .collect();
        let mut arms = self.join_lists(arms, crate::program::sexpr);
        // The value then reaches each pattern of a list, not only the first.
        let listed: Vec<&BigInt> = arms
            .iter()
            .flat_map(|(p, _)| match p {
                Pattern::List(ps) => ps.as_slice(),
                _ => &[],
            })
            .filter_map(|p| match p {
                Pattern::Int(n, _) => Some(n),
                _ => None,
            })
            .collect();
        if !listed.is_empty() {
            // Choice 0 keeps the scrutinee; choice k takes pattern k of the lists.
            let k = self.isolated(Lane::List, |b| b.tape.index(listed.len() + 1));
            if let Some(n) = k.checked_sub(1).and_then(|k| listed.get(k)) {
                scrutinee = SExpr::Int((*n).clone(), Radix::Dec);
            }
        }
        // An integer has no last value, so `_` is always there.
        arms.push((Pattern::Wild, self.sexpr(kind, d, r)));
        SExpr::Match(matched(scrutinee, arms))
    }

    fn int_pattern(&mut self, v: i64) -> Pattern {
        let radix = match self.tape.below(4) {
            2 => Radix::Hex,
            3 => Radix::Bin,
            _ => Radix::Dec,
        };
        Pattern::Int(BigInt::from(v), radix)
    }

    fn bool_match(&mut self, kind: Kind, d: u32, r: Reach<'_>) -> SExpr {
        let scrutinee = self.sexpr(Kind::Bool, d, r);
        let first = self.tape.flag();
        let mut arms = Vec::new();
        match self.tape.below(3) {
            0 => {
                for b in [first, !first] {
                    arms.push((Pattern::Bool(b), self.sexpr(kind, d, r)));
                }
            }
            1 => {
                arms.push((Pattern::Bool(first), self.sexpr(kind, d, r)));
                arms.push((Pattern::Wild, self.sexpr(kind, d, r)));
            }
            _ => arms.push((Pattern::Wild, self.sexpr(kind, d, r))),
        }
        let arms = self.join_lists(arms, crate::program::sexpr);
        SExpr::Match(matched(scrutinee, arms))
    }

    /// A match on an enum value: a subset of the variants in shuffled
    /// order, and `_` unless the arms list each of the `2^W` tags.
    fn enum_match(
        &mut self,
        scrutinee: SExpr,
        def: &EnumDef,
        kind: Kind,
        d: u32,
        r: Reach<'_>,
    ) -> SExpr {
        let listed = self.listed_variants(def);
        let wild = listed.len() < 1usize << def.tag_width;
        let mut arms = Vec::new();
        for v in &listed {
            let (pattern, binders) = self.variant_pattern(def, v);
            let mut names = r.names.to_vec();
            names.extend(binders.iter().map(|b| (b.clone(), STy::Bool)));
            let inner = Reach {
                names: &names,
                fns: r.fns,
                envs: r.envs,
            };
            let body = match binders.first() {
                Some(b) if kind == Kind::Bool && self.tape.flag() => SExpr::Name(b.clone()),
                _ => self.sexpr(kind, d, inner),
            };
            arms.push((pattern, body));
        }
        let mut arms = self.join_lists(arms, crate::program::sexpr);
        if wild {
            arms.push((Pattern::Wild, self.sexpr(kind, d, r)));
        }
        SExpr::Match(matched(scrutinee, arms))
    }

    /// A random subset of the variants, in shuffled order.
    pub(super) fn listed_variants(&mut self, def: &EnumDef) -> Vec<Variant> {
        let mut vs = def.variants.clone();
        for i in (1..vs.len()).rev() {
            let j = self.tape.index(i + 1);
            vs.swap(i, j);
        }
        // Choice 0 lists the most variants, which can complete the match.
        let keep = vs.len() - self.tape.index(vs.len() + 1);
        vs.truncate(keep);
        vs
    }

    /// `E::V(B0, _)`: a binder or `_` for each payload leaf. The binders
    /// of `Bool` leaves are the names that an arm of kind `Bool` reads; the
    /// others are never read, so the arm is a plain expression. The second
    /// result lists the readable binders.
    fn variant_pattern(&mut self, def: &EnumDef, v: &Variant) -> (Pattern, Vec<String>) {
        let mut readable = Vec::new();
        let binders = v
            .payload
            .iter()
            .map(|t| {
                if self.tape.below(4) == 0 {
                    return None;
                }
                let name = format!("B{}", self.binders);
                self.binders += 1;
                if *t == Scalar::Bool {
                    readable.push(name.clone());
                }
                Some(name)
            })
            .collect();
        (
            Pattern::Variant(def.name.clone(), v.name.clone(), binders),
            readable,
        )
    }

    /// A static `match` on an enum value whose arms have one finite type
    /// `t`, with a payload leaf of `t` as the result in some arms. The
    /// record of a `diagnostic` shows the unpack of the leaf (ADR 0025).
    /// The caller is on the side tape.
    pub(super) fn finite_match(&mut self, r: Reach<'_>) -> Option<SExpr> {
        let def = self.pick_enum()?;
        let with: Vec<(&Variant, usize, Scalar)> = def
            .variants
            .iter()
            .flat_map(|v| v.payload.iter().enumerate().map(move |(i, t)| (v, i, *t)))
            .collect();
        let (_, _, t) = *with.get(self.tape.index(with.len()))?;
        let scrutinee = self.enum_value(&def, r);
        let wild = def.variants.len() < 1usize << def.tag_width;
        let mut arms = Vec::new();
        for v in &def.variants {
            let at = v.payload.iter().position(|p| *p == t);
            let binders: Vec<Option<String>> = (0..v.payload.len())
                .map(|i| {
                    (Some(i) == at).then(|| {
                        let name = format!("B{}", self.binders);
                        self.binders += 1;
                        name
                    })
                })
                .collect();
            let body = match binders.iter().flatten().next() {
                Some(b) => SExpr::Name(b.clone()),
                None => self.finite_constant(t),
            };
            arms.push((
                Pattern::Variant(def.name.clone(), v.name.clone(), binders),
                body,
            ));
        }
        if wild {
            arms.push((Pattern::Wild, self.finite_constant(t)));
        }
        note!(self, finite_matches);
        Some(SExpr::Match(matched(scrutinee, arms)))
    }

    /// A static value of the finite type `t`.
    fn finite_constant(&mut self, t: Scalar) -> SExpr {
        match t {
            Scalar::Bool => SExpr::Bool(self.tape.flag()),
            Scalar::UInt(w) => SExpr::Convert(STy::UInt(w), Box::new(self.finite_in(t))),
            Scalar::SInt(w) => SExpr::Convert(STy::SInt(w), Box::new(self.finite_in(t))),
        }
    }

    /// A literal that fits `t`.
    fn finite_in(&mut self, t: Scalar) -> SExpr {
        let ty = match t {
            Scalar::UInt(w) => STy::UInt(w),
            Scalar::SInt(w) => STy::SInt(w),
            Scalar::Bool => return int(0),
        };
        let n = self.finite_value(&ty, 3);
        self.finite_literal(n)
    }
}

/// The arms of a `match` on `scrutinee`.
pub(super) fn matched<S, E>(scrutinee: S, arms: Vec<(Pattern, E)>) -> Match<S, E> {
    Match {
        scrutinee: Box::new(scrutinee),
        arms,
    }
}
