//! Read-only, independently replayed lemma bank for `prover`.
//!
//! Loads JSONL discovery archives without depending on `crates/discover`.
//! Every loaded lemma is replayed through `verify::logic::Certificate::check`
//! before entering the index. Every instantiated proof is replayed against the
//! target `Problem` before returning.

use crate::{ProverConfig, SolveOutcome, Strategy};
use expr::{
    Expr, Poly, PolyLimits, RelOp, Relation,
    logic::{Formula, Sort, Statement},
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use serde::{Deserialize, Serialize};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::{File, OpenOptions},
    io::{BufRead, BufReader, Write},
    path::Path,
    sync::{
        Mutex, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};
use verify::{
    EvidenceLevel, L0Rule, Problem, ProofCert, RadicalLift,
    logic::{Certificate, Goal, Rule},
    verify_proof,
};

type Bindings = BTreeMap<String, Expr>;

static HITS: AtomicUsize = AtomicUsize::new(0);
static LOCAL_ATTEMPTS: AtomicUsize = AtomicUsize::new(0);
static LOCAL_TERM_HITS: AtomicUsize = AtomicUsize::new(0);
static LOCAL_ARITY2_TERM_HITS: AtomicUsize = AtomicUsize::new(0);
static LOCAL_HITS: AtomicUsize = AtomicUsize::new(0);
static LOCAL_ARITY2_HITS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static IN_LOCAL_REWRITE: Cell<bool> = const { Cell::new(false) };
}

struct LocalRewriteGuard(bool);

impl LocalRewriteGuard {
    fn enter() -> Option<Self> {
        IN_LOCAL_REWRITE.with(|flag| {
            if flag.get() {
                None
            } else {
                flag.set(true);
                Some(Self(true))
            }
        })
    }
}

impl Drop for LocalRewriteGuard {
    fn drop(&mut self) {
        if self.0 {
            IN_LOCAL_REWRITE.with(|flag| flag.set(false));
        }
    }
}

/// Total number of proofs returned by the global `LemmaBank` in this process.
pub fn hits() -> usize {
    HITS.load(Ordering::Relaxed)
}

/// Total number of root additive goals where `try_prove_local` matched at least one term.
pub fn local_attempts() -> usize {
    LOCAL_ATTEMPTS.load(Ordering::Relaxed)
}

/// Total number of individual additive terms rewritten by `try_prove_local`.
pub fn local_term_hits() -> usize {
    LOCAL_TERM_HITS.load(Ordering::Relaxed)
}

/// Total number of individual additive terms rewritten by `try_prove_local` using 2-var lemmas.
pub fn local_arity2_term_hits() -> usize {
    LOCAL_ARITY2_TERM_HITS.load(Ordering::Relaxed)
}

/// Total number of independently verified proofs returned by `try_prove_local`.
pub fn local_hits() -> usize {
    LOCAL_HITS.load(Ordering::Relaxed)
}

/// Total number of independently verified proofs returned by `try_prove_local` using at least one 2-var lemma.
pub fn local_arity2_hits() -> usize {
    LOCAL_ARITY2_HITS.load(Ordering::Relaxed)
}

#[derive(Serialize)]
struct StatsEvent<'a> {
    event: &'a str,
    goal: String,
    term_hits: usize,
    arity1_term_hits: usize,
    arity2_term_hits: usize,
    used_arity2: bool,
    cum_hits: usize,
    cum_local_attempts: usize,
    cum_local_term_hits: usize,
    cum_local_arity2_term_hits: usize,
    cum_local_hits: usize,
    cum_local_arity2_hits: usize,
}

fn stats_log_file() -> Option<&'static Mutex<File>> {
    static STATS_LOG: OnceLock<Option<Mutex<File>>> = OnceLock::new();
    STATS_LOG
        .get_or_init(|| {
            let path = std::env::var("GENESIS_LEMMAS_STATS").ok()?;
            if path.is_empty() {
                return None;
            }
            let p = Path::new(&path);
            if let Some(parent) = p.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = std::fs::create_dir_all(parent);
            }
            let file = OpenOptions::new().create(true).append(true).open(p).ok()?;
            Some(Mutex::new(file))
        })
        .as_ref()
}

fn log_stats_event(
    event: &str,
    problem: &Problem,
    term_hits: usize,
    arity1_term_hits: usize,
    arity2_term_hits: usize,
    used_arity2: bool,
) {
    let Some(lock) = stats_log_file() else {
        return;
    };
    let rec = StatsEvent {
        event,
        goal: problem.goal.to_string(),
        term_hits,
        arity1_term_hits,
        arity2_term_hits,
        used_arity2,
        cum_hits: hits(),
        cum_local_attempts: local_attempts(),
        cum_local_term_hits: local_term_hits(),
        cum_local_arity2_term_hits: local_arity2_term_hits(),
        cum_local_hits: local_hits(),
        cum_local_arity2_hits: local_arity2_hits(),
    };
    if let Ok(mut guard) = lock.lock()
        && serde_json::to_writer(&mut *guard, &rec).is_ok()
    {
        let _ = writeln!(guard);
    }
}

#[derive(Deserialize)]
struct ArchiveRow {
    source: ArchiveSource,
    evidence: ArchiveEvidence,
    level: EvidenceLevel,
}

#[derive(Deserialize)]
struct ArchiveSource {
    claim: ArchiveClaim,
}

#[derive(Deserialize)]
enum ArchiveClaim {
    Formula(Statement),
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
enum ArchiveEvidence {
    Proof(Certificate),
    #[serde(other)]
    Other,
}

fn matches_term(a: &Expr, b: &Expr, m: &mut Bindings) -> bool {
    use Expr::*;
    match (a, b) {
        (Var(x), _) => m.entry(x.clone()).or_insert_with(|| b.clone()) == b,
        (Num(x), Num(y)) => x == y,
        (Neg(x), Neg(y)) => matches_term(x, y, m),
        (Add(x, y), Add(u, v))
        | (Sub(x, y), Sub(u, v))
        | (Mul(x, y), Mul(u, v))
        | (Div(x, y), Div(u, v))
        | (Pow(x, y), Pow(u, v)) => matches_term(x, u, m) && matches_term(y, v, m),
        (Call(f, x), Call(g, y)) => {
            f == g && x.len() == y.len() && x.iter().zip(y).all(|(a, b)| matches_term(a, b, m))
        }
        _ => false,
    }
}

fn instantiate_with_len(
    c: &ProofCert,
    m: &Bindings,
    indices: &[usize],
    target_assumptions: usize,
) -> Option<ProofCert> {
    if c.homogenization.is_some() || !c.radical_lifts.is_empty() {
        return None;
    }
    let mut c = c.clone();
    let replace = |e: &mut Expr| *e = e.substitute(m);
    if let Some(cs) = &mut c.case_split {
        replace(&mut cs.split_expr);
        let mut child_indices = indices.to_vec();
        child_indices.push(target_assumptions);
        *cs.nonneg_branch =
            instantiate_with_len(&cs.nonneg_branch, m, &child_indices, target_assumptions + 1)?;
        *cs.nonpos_branch =
            instantiate_with_len(&cs.nonpos_branch, m, &child_indices, target_assumptions + 1)?;
        return Some(c);
    }
    for (expr, _) in &mut c.denom_guards {
        replace(expr);
    }
    for rule in &mut c.steps {
        use L0Rule::*;
        match rule {
            Assume(i) => *i = *indices.get(*i)?,
            SquareNonNeg(x) | DivPosFactor { quotient: x, .. } => replace(x),
            PolyIdentity {
                target,
                ideal_terms,
                ..
            } => {
                replace(target);
                for (expr, _) in ideal_terms {
                    replace(expr);
                }
            }
            RadicalNonNeg(_) | RadicalEq(_) | HomogUnit => return None,
            ConstPos(_)
            | ConstZero
            | AddNonNeg(..)
            | MulNonNeg(..)
            | MulPos(..)
            | WeakenGtToGe(_)
            | InvertPos(_)
            | InvertNeg(_)
            | NonNegSquareDiff { .. } => {}
        }
    }
    Some(c)
}

struct Entry {
    problem: Problem,
    leaf: ProofCert,
    residual: Option<Poly>,
}

fn gap_poly(r: &Relation, limits: PolyLimits) -> Option<(RelOp, Poly)> {
    let (op, a, b) = match r.op {
        RelOp::Ge | RelOp::Gt | RelOp::Eq => (r.op, &r.lhs, &r.rhs),
        RelOp::Le => (RelOp::Ge, &r.rhs, &r.lhs),
        RelOp::Lt => (RelOp::Gt, &r.rhs, &r.lhs),
        RelOp::Ne => return None,
    };
    Some((
        op,
        Poly::from_expr(&Expr::mk_sub(a.clone(), b.clone()), limits).ok()?,
    ))
}

fn poly_ratio(a: &Poly, b: &Poly) -> Option<BigRational> {
    if a.terms().len() != b.terms().len() || a.is_zero() {
        return None;
    }
    let mut ratio: Option<BigRational> = None;
    for (m, ca) in a.terms() {
        let cb = b.terms().get(m)?;
        if cb.is_zero() {
            return None;
        }
        let r = ca / cb;
        match &ratio {
            None => ratio = Some(r),
            Some(prev) if *prev != r => return None,
            _ => {}
        }
    }
    ratio
}

impl Entry {
    fn apply_syntactic(&self, target: &Problem, limits: PolyLimits) -> Option<ProofCert> {
        if self.problem.goal.op != target.goal.op
            || self.problem.assumptions.len() > target.assumptions.len()
        {
            return None;
        }
        let mut m = Bindings::new();
        if !matches_term(&self.problem.goal.lhs, &target.goal.lhs, &mut m) {
            return None;
        }
        if !matches_term(&self.problem.goal.rhs, &target.goal.rhs, &mut m) {
            return None;
        }
        if self.problem.variables.iter().any(|v| !m.contains_key(v)) {
            return None;
        }
        let indices = self
            .problem
            .assumptions
            .iter()
            .map(|r| {
                let fact = Relation {
                    lhs: r.lhs.substitute(&m),
                    rhs: r.rhs.substitute(&m),
                    op: r.op,
                };
                target.assumptions.iter().position(|a| *a == fact)
            })
            .collect::<Option<Vec<_>>>()?;
        let cert = instantiate_with_len(&self.leaf, &m, &indices, target.assumptions.len())?;
        target.check_proof(&cert, limits).ok()?;
        Some(cert)
    }

    fn apply_scaled_poly(&self, target: &Problem, limits: PolyLimits) -> Option<ProofCert> {
        let src_res = self.residual.as_ref()?;
        if self.problem.variables.len() != target.variables.len()
            || self.problem.variables.len() > 4
            || self.problem.assumptions.len() > target.assumptions.len()
        {
            return None;
        }
        let (t_op, t_res) = gap_poly(&target.goal, limits)?;
        if t_op != self.problem.goal.op || t_res.terms().len() != src_res.terms().len() {
            return None;
        }
        // Try variable renaming maps (identity first, then permutations up to 4 vars).
        let mut perm = target.variables.clone();
        let mut perms = vec![];
        fn gen_perms(a: &mut [String], i: usize, out: &mut Vec<Vec<String>>) {
            if i == a.len() {
                out.push(a.to_vec());
                return;
            }
            for j in i..a.len() {
                a.swap(i, j);
                gen_perms(a, i + 1, out);
                a.swap(i, j);
            }
        }
        gen_perms(&mut perm, 0, &mut perms);
        for order in perms {
            let m: Bindings = self
                .problem
                .variables
                .iter()
                .cloned()
                .zip(order.iter().map(Expr::var))
                .collect();
            let Some(renamed) = Poly::from_expr(&src_res.to_expr().substitute(&m), limits).ok()
            else {
                continue;
            };
            let Some(scale) = poly_ratio(&t_res, &renamed) else {
                continue;
            };
            if !scale.is_positive() {
                continue;
            }
            let Some(indices) = self
                .problem
                .assumptions
                .iter()
                .map(|r| {
                    let fact = Relation {
                        lhs: r.lhs.substitute(&m),
                        rhs: r.rhs.substitute(&m),
                        op: r.op,
                    };
                    target.assumptions.iter().position(|a| *a == fact)
                })
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            if let Some(cert) =
                instantiate_with_len(&self.leaf, &m, &indices, target.assumptions.len())
            {
                if scale == BigRational::from_integer(1.into())
                    && target.check_proof(&cert, limits).is_ok()
                {
                    return Some(cert);
                }
                if cert.case_split.is_none()
                    && cert.homogenization.is_none()
                    && cert.radical_lifts.is_empty()
                {
                    let mut scaled = cert;
                    let s_step = scaled.steps.len();
                    scaled.steps.push(L0Rule::ConstPos(scale));
                    let prod = scaled.steps.len();
                    scaled
                        .steps
                        .push(L0Rule::MulNonNeg(s_step, scaled.conclusion));
                    let end = scaled.steps.len();
                    scaled.steps.push(L0Rule::PolyIdentity {
                        target: t_res.to_expr(),
                        base: Some(prod),
                        ideal_terms: vec![],
                    });
                    scaled.conclusion = end;
                    if target.check_proof(&scaled, limits).is_ok() {
                        return Some(scaled);
                    }
                }
            }
        }
        None
    }
}

/// Permutation-invariant, positive-scale-invariant signature of a polynomial relation.
type PolySig = (RelOp, usize, usize, u32, Vec<Vec<u32>>);

fn poly_signature(op: RelOp, arity: usize, p: &Poly) -> PolySig {
    let mut total_deg = 0u32;
    let mut monoms: Vec<Vec<u32>> = Vec::with_capacity(p.terms().len());
    for m in p.terms().keys() {
        let mut exps: Vec<u32> = m.powers().values().copied().filter(|&e| e > 0).collect();
        let d: u32 = exps.iter().sum();
        if d > total_deg {
            total_deg = d;
        }
        exps.sort_unstable_by(|a, b| b.cmp(a));
        monoms.push(exps);
    }
    monoms.sort_unstable();
    (op, arity, p.terms().len(), total_deg, monoms)
}

/// Read-only bank of independently replayed L0 / `CaseSplitCert` lemmas.
#[derive(Default)]
pub struct LemmaBank {
    by_head: HashMap<(RelOp, std::mem::Discriminant<Expr>), Vec<usize>>,
    by_sig: HashMap<PolySig, Vec<usize>>,
    entries: Vec<Entry>,
    local_index: LocalIndex,
}

const MAX_LOCAL_AST_SIZE: usize = 64;
const MAX_CANDIDATE_SUBTERMS: usize = 24;
const MAX_PAIR_SUBTERMS: usize = 12;
const MAX_CANDIDATE_PAIRS: usize = 24;
const MAX_LOCAL_CANDIDATES: usize = 2;
const SYM_TEST_VAR: &str = "__lb_sym_t";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum BoundDir {
    /// `pattern(...) >= bound(...)`
    Ge,
    /// `pattern(...) <= bound(...)`
    Le,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SignReq {
    /// Unconditional (no assumptions).
    Any,
    /// Requires `e >= 0`.
    NonNeg,
    /// Requires `e > 0`.
    Pos,
}

impl SignReq {
    fn strengthen(self, other: Self) -> Self {
        match (self, other) {
            (Self::Pos, _) | (_, Self::Pos) => Self::Pos,
            (Self::NonNeg, _) | (_, Self::NonNeg) => Self::NonNeg,
            (Self::Any, Self::Any) => Self::Any,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AssumeSpec {
    var_slot: usize,
    req: SignReq,
}

/// Lexicographic complexity score: strictly smaller is simpler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ExprCost {
    radicals: usize,
    coupled_denoms: usize,
    var_denoms: usize,
    max_degree: u32,
    ast_size: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum ShapeNode {
    VarSlot(u8),
    Num(BigRational),
    Neg(Box<ShapeNode>),
    Add(Vec<ShapeNode>),
    Mul(Vec<ShapeNode>),
    Div(Box<ShapeNode>, Box<ShapeNode>),
    Pow(Box<ShapeNode>, Box<ShapeNode>),
    Call(String, Vec<ShapeNode>),
}

/// Structural shape key for 1-variable and 2-variable local-bound lookup in expected `O(1)`.
/// Encodes AC-normalized operator skeleton, literal exponents, rational constants, and repeated
/// occurrences of each pattern variable slot (`VarSlot(0)`, `VarSlot(1)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ShapeKey(ShapeNode);

impl ShapeKey {
    fn from_pattern(expr: &Expr, pat_vars: &[String]) -> Option<Self> {
        if pat_vars.is_empty() || pat_vars.len() > 2 {
            return None;
        }
        let mut saw_mask = 0u8;
        let node = Self::build_generic(expr, &mut |e| {
            if let Expr::Var(v) = e
                && let Some(idx) = pat_vars.iter().position(|pv| pv == v)
            {
                saw_mask |= 1u8 << idx;
                return Some(ShapeNode::VarSlot(idx as u8));
            }
            None
        })?;
        let expected_mask = (1u8 << pat_vars.len()) - 1;
        (saw_mask == expected_mask).then_some(Self(node))
    }

    fn from_target_slots(target: &Expr, slots: &[&Expr]) -> Option<Self> {
        if slots.is_empty() || slots.len() > 2 {
            return None;
        }
        let mut saw_mask = 0u8;
        let node = Self::build_generic(target, &mut |e| {
            for (idx, slot) in slots.iter().enumerate() {
                if e == *slot {
                    saw_mask |= 1u8 << idx;
                    return Some(ShapeNode::VarSlot(idx as u8));
                }
            }
            None
        })?;
        let expected_mask = (1u8 << slots.len()) - 1;
        (saw_mask == expected_mask).then_some(Self(node))
    }

    fn negate_node(node: ShapeNode) -> ShapeNode {
        match node {
            ShapeNode::Neg(inner) => *inner,
            ShapeNode::Num(r) => ShapeNode::Num(-r),
            other => ShapeNode::Neg(Box::new(other)),
        }
    }

    fn flatten_add<F>(
        expr: &Expr,
        negated: bool,
        out: &mut Vec<ShapeNode>,
        match_leaf: &mut F,
    ) -> Option<()>
    where
        F: FnMut(&Expr) -> Option<ShapeNode>,
    {
        if let Some(leaf) = match_leaf(expr) {
            out.push(if negated {
                Self::negate_node(leaf)
            } else {
                leaf
            });
            return Some(());
        }
        match expr {
            Expr::Add(a, b) => {
                Self::flatten_add(a, negated, out, match_leaf)?;
                Self::flatten_add(b, negated, out, match_leaf)?;
                Some(())
            }
            Expr::Sub(a, b) => {
                Self::flatten_add(a, negated, out, match_leaf)?;
                Self::flatten_add(b, !negated, out, match_leaf)?;
                Some(())
            }
            Expr::Neg(a) => Self::flatten_add(a, !negated, out, match_leaf),
            Expr::Num(r) => {
                out.push(ShapeNode::Num(if negated { -r } else { r.clone() }));
                Some(())
            }
            _ => {
                let node = Self::build_generic(expr, match_leaf)?;
                out.push(if negated {
                    Self::negate_node(node)
                } else {
                    node
                });
                Some(())
            }
        }
    }

    fn flatten_mul<F>(
        expr: &Expr,
        coeff: &mut BigRational,
        factors: &mut Vec<ShapeNode>,
        match_leaf: &mut F,
    ) -> Option<()>
    where
        F: FnMut(&Expr) -> Option<ShapeNode>,
    {
        if let Some(leaf) = match_leaf(expr) {
            factors.push(leaf);
            return Some(());
        }
        match expr {
            Expr::Mul(a, b) => {
                Self::flatten_mul(a, coeff, factors, match_leaf)?;
                Self::flatten_mul(b, coeff, factors, match_leaf)?;
                Some(())
            }
            Expr::Div(a, b) => {
                if let Expr::Num(r) = b.as_ref()
                    && !r.is_zero()
                {
                    *coeff = coeff.clone() / r;
                    Self::flatten_mul(a, coeff, factors, match_leaf)?;
                    return Some(());
                }
                factors.push(Self::build_generic(expr, match_leaf)?);
                Some(())
            }
            Expr::Neg(a) => {
                *coeff = -coeff.clone();
                Self::flatten_mul(a, coeff, factors, match_leaf)
            }
            Expr::Num(r) => {
                *coeff *= r;
                Some(())
            }
            _ => {
                factors.push(Self::build_generic(expr, match_leaf)?);
                Some(())
            }
        }
    }

    fn build_generic<F>(expr: &Expr, match_leaf: &mut F) -> Option<ShapeNode>
    where
        F: FnMut(&Expr) -> Option<ShapeNode>,
    {
        if let Some(leaf) = match_leaf(expr) {
            return Some(leaf);
        }
        match expr {
            Expr::Var(_) => None,
            Expr::Num(r) => Some(ShapeNode::Num(r.clone())),
            Expr::Neg(a) => Some(Self::negate_node(Self::build_generic(a, match_leaf)?)),
            Expr::Add(_, _) | Expr::Sub(_, _) => {
                let mut items = Vec::new();
                Self::flatten_add(expr, false, &mut items, match_leaf)?;
                items.sort();
                if items.len() == 1 {
                    items.into_iter().next()
                } else {
                    Some(ShapeNode::Add(items))
                }
            }
            Expr::Mul(_, _) => {
                let mut coeff = BigRational::one();
                let mut factors = Vec::new();
                Self::flatten_mul(expr, &mut coeff, &mut factors, match_leaf)?;
                if coeff.is_zero() || factors.is_empty() {
                    return Some(ShapeNode::Num(coeff));
                }
                let neg = coeff.is_negative();
                let abs_c = coeff.abs();
                if !abs_c.is_one() {
                    factors.push(ShapeNode::Num(abs_c));
                }
                factors.sort();
                let core = if factors.len() == 1 {
                    factors.into_iter().next()?
                } else {
                    ShapeNode::Mul(factors)
                };
                Some(if neg { Self::negate_node(core) } else { core })
            }
            Expr::Div(a, b) => {
                if let Expr::Num(r) = b.as_ref()
                    && !r.is_zero()
                {
                    let mut coeff = r.recip();
                    let mut factors = Vec::new();
                    Self::flatten_mul(a, &mut coeff, &mut factors, match_leaf)?;
                    if coeff.is_zero() || factors.is_empty() {
                        return Some(ShapeNode::Num(coeff));
                    }
                    let neg = coeff.is_negative();
                    let abs_c = coeff.abs();
                    if !abs_c.is_one() {
                        factors.push(ShapeNode::Num(abs_c));
                    }
                    factors.sort();
                    let core = if factors.len() == 1 {
                        factors.into_iter().next()?
                    } else {
                        ShapeNode::Mul(factors)
                    };
                    return Some(if neg { Self::negate_node(core) } else { core });
                }
                Some(ShapeNode::Div(
                    Box::new(Self::build_generic(a, match_leaf)?),
                    Box::new(Self::build_generic(b, match_leaf)?),
                ))
            }
            Expr::Pow(a, b) => Some(ShapeNode::Pow(
                Box::new(Self::build_generic(a, match_leaf)?),
                Box::new(Self::build_generic(b, match_leaf)?),
            )),
            Expr::Call(f, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(Self::build_generic(a, match_leaf)?);
                }
                Some(ShapeNode::Call(f.clone(), out))
            }
        }
    }
}

struct LocalEntry {
    vars: Vec<String>,
    dir: BoundDir,
    bound: Expr,
    bound_cost: ExprCost,
    assume_specs: Vec<AssumeSpec>,
    var_sign_reqs: Vec<SignReq>,
    symmetric: bool,
    problem: Problem,
    leaf: ProofCert,
    /// Precomputed sign (`+1`, `-1`, or `0`) of each `leaf.denom_guards` expression on the domain.
    guard_signs: Vec<i8>,
}

#[derive(Default)]
struct LocalIndex {
    buckets: HashMap<(BoundDir, ShapeKey), Vec<usize>>,
    entries: Vec<LocalEntry>,
    arity2_count: usize,
}

impl LocalIndex {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn arity2_len(&self) -> usize {
        self.arity2_count
    }

    fn index_verified(&mut self, problem: &Problem, leaf: &ProofCert) {
        let arity = problem.variables.len();
        if !(arity == 1 || arity == 2)
            || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
            || leaf.homogenization.is_some()
            || leaf.case_split.is_some()
        {
            return;
        }
        if problem.goal.lhs.has_abs()
            || problem.goal.rhs.has_abs()
            || problem.goal.lhs.has_transcendental()
            || problem.goal.rhs.has_transcendental()
        {
            return;
        }
        let Some((assume_specs, var_sign_reqs)) =
            extract_assume_specs(&problem.assumptions, &problem.variables)
        else {
            return;
        };
        let guard_signs = infer_lemma_guard_signs(&problem.variables, leaf);

        let candidates = match problem.goal.op {
            RelOp::Ge => [
                (BoundDir::Ge, &problem.goal.lhs, &problem.goal.rhs),
                (BoundDir::Le, &problem.goal.rhs, &problem.goal.lhs),
            ],
            RelOp::Le => [
                (BoundDir::Le, &problem.goal.lhs, &problem.goal.rhs),
                (BoundDir::Ge, &problem.goal.rhs, &problem.goal.lhs),
            ],
            _ => return,
        };

        for (dir, pattern, bound) in candidates {
            if ast_size(pattern) > MAX_LOCAL_AST_SIZE {
                continue;
            }
            let pat_cost = expr_cost(pattern);
            let bound_cost = expr_cost(bound);
            if bound_cost >= pat_cost {
                continue;
            }
            let Some(shape) = ShapeKey::from_pattern(pattern, &problem.variables) else {
                continue;
            };
            let symmetric = if arity == 2 && var_sign_reqs[0] == var_sign_reqs[1] {
                let swapped = vec![problem.variables[1].clone(), problem.variables[0].clone()];
                ShapeKey::from_pattern(pattern, &swapped).as_ref() == Some(&shape)
                    && matches!(
                        (
                            ShapeKey::from_pattern(bound, &problem.variables),
                            ShapeKey::from_pattern(bound, &swapped),
                        ),
                        (Some(a), Some(b)) if a == b
                    )
            } else {
                false
            };
            let idx = self.entries.len();
            self.entries.push(LocalEntry {
                vars: problem.variables.clone(),
                dir,
                bound: bound.clone(),
                bound_cost,
                assume_specs: assume_specs.clone(),
                var_sign_reqs: var_sign_reqs.clone(),
                symmetric,
                problem: problem.clone(),
                leaf: leaf.clone(),
                guard_signs: guard_signs.clone(),
            });
            if arity == 2 {
                self.arity2_count += 1;
            }
            let bucket = self.buckets.entry((dir, shape)).or_default();
            bucket.push(idx);
            let entries = &self.entries;
            bucket.sort_by_key(|&i| entries[i].bound_cost);
        }
    }
}

fn ast_size(e: &Expr) -> usize {
    match e {
        Expr::Num(_) | Expr::Var(_) => 1,
        Expr::Neg(a) => 1 + ast_size(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
            1 + ast_size(a) + ast_size(b)
        }
        Expr::Call(_, args) => 1 + args.iter().map(ast_size).sum::<usize>(),
    }
}

fn radical_count(e: &Expr) -> usize {
    match e {
        Expr::Num(_) | Expr::Var(_) => 0,
        Expr::Neg(a) => radical_count(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            radical_count(a) + radical_count(b)
        }
        Expr::Pow(base, exp) => {
            let here = usize::from(
                matches!(exp.eval_rational(&BTreeMap::new()), Ok(r) if !r.is_integer()),
            );
            here + radical_count(base) + radical_count(exp)
        }
        Expr::Call(name, args) => {
            let here = usize::from(name == "sqrt");
            here + args.iter().map(radical_count).sum::<usize>()
        }
    }
}

fn structural_degree(e: &Expr) -> u32 {
    match e {
        Expr::Num(_) => 0,
        Expr::Var(_) => 1,
        Expr::Neg(a) => structural_degree(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Div(a, b) => {
            structural_degree(a).max(structural_degree(b))
        }
        Expr::Mul(a, b) => structural_degree(a).saturating_add(structural_degree(b)),
        Expr::Pow(a, exp) => {
            let base_d = structural_degree(a);
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r.is_integer()
                && let Some(k) = r.numer().magnitude().to_u32()
            {
                base_d.saturating_mul(k)
            } else {
                base_d
            }
        }
        Expr::Call(_, args) => args.iter().map(structural_degree).max().unwrap_or(0),
    }
}

fn expr_cost(e: &Expr) -> ExprCost {
    let denoms = e.denominators();
    let mut var_denoms = 0usize;
    let mut coupled_denoms = 0usize;
    for d in &denoms {
        let nv = d.free_vars().len();
        if nv >= 1 {
            var_denoms += 1;
            coupled_denoms += nv.saturating_sub(1);
        }
    }
    ExprCost {
        radicals: radical_count(e),
        coupled_denoms,
        var_denoms,
        max_degree: structural_degree(e),
        ast_size: ast_size(e),
    }
}

fn match_var_sign(a: &Relation, var: &str) -> Option<SignReq> {
    let v = Expr::var(var);
    let zero = Expr::int(0);
    match a.op {
        RelOp::Gt if a.lhs == v && a.rhs == zero => Some(SignReq::Pos),
        RelOp::Lt if a.lhs == zero && a.rhs == v => Some(SignReq::Pos),
        RelOp::Ge if a.lhs == v && a.rhs == zero => Some(SignReq::NonNeg),
        RelOp::Le if a.lhs == zero && a.rhs == v => Some(SignReq::NonNeg),
        _ => None,
    }
}

fn extract_assume_specs(
    assumptions: &[Relation],
    vars: &[String],
) -> Option<(Vec<AssumeSpec>, Vec<SignReq>)> {
    let mut specs = Vec::with_capacity(assumptions.len());
    let mut var_reqs = vec![SignReq::Any; vars.len()];
    for a in assumptions {
        let mut matched = None;
        for (slot, var) in vars.iter().enumerate() {
            if let Some(req) = match_var_sign(a, var) {
                matched = Some((slot, req));
                break;
            }
        }
        let (slot, req) = matched?;
        specs.push(AssumeSpec {
            var_slot: slot,
            req,
        });
        var_reqs[slot] = var_reqs[slot].strengthen(req);
    }
    Some((specs, var_reqs))
}

fn unlift_radicals(expr: &Expr, lifts: &[RadicalLift]) -> Expr {
    let mut cur = expr.clone();
    for lift in lifts.iter().rev() {
        let rep = if lift.degree == 2 {
            Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()])
        } else {
            Expr::mk_pow(
                lift.radicand.clone(),
                Expr::mk_div(Expr::int(1), Expr::int(i64::from(lift.degree))),
            )
        };
        let mut map = BTreeMap::new();
        map.insert(lift.var.clone(), rep);
        cur = cur.substitute(&map);
    }
    cur
}

fn infer_lemma_guard_signs(vars: &[String], leaf: &ProofCert) -> Vec<i8> {
    let envs: Vec<BTreeMap<String, expr::Interval>> = if vars.len() == 1 {
        let samples = [
            BigRational::from_integer(BigInt::from(1)),
            BigRational::from_integer(BigInt::from(2)),
            BigRational::new(BigInt::from(1), BigInt::from(2)),
            BigRational::from_integer(BigInt::from(3)),
        ];
        samples
            .into_iter()
            .map(|s| {
                let mut env = BTreeMap::new();
                env.insert(vars[0].clone(), expr::Interval::point(s));
                env
            })
            .collect()
    } else if vars.len() == 2 {
        let pairs = [
            (
                BigRational::from_integer(BigInt::from(1)),
                BigRational::from_integer(BigInt::from(1)),
            ),
            (
                BigRational::from_integer(BigInt::from(2)),
                BigRational::from_integer(BigInt::from(1)),
            ),
            (
                BigRational::from_integer(BigInt::from(1)),
                BigRational::from_integer(BigInt::from(2)),
            ),
            (
                BigRational::new(BigInt::from(1), BigInt::from(2)),
                BigRational::from_integer(BigInt::from(3)),
            ),
            (
                BigRational::from_integer(BigInt::from(3)),
                BigRational::new(BigInt::from(1), BigInt::from(2)),
            ),
        ];
        pairs
            .into_iter()
            .map(|(s0, s1)| {
                let mut env = BTreeMap::new();
                env.insert(vars[0].clone(), expr::Interval::point(s0));
                env.insert(vars[1].clone(), expr::Interval::point(s1));
                env
            })
            .collect()
    } else {
        vec![]
    };
    leaf.denom_guards
        .iter()
        .map(|(g_expr, _)| {
            let unlifted = unlift_radicals(g_expr, &leaf.radical_lifts);
            let mut inferred = 0i8;
            for env in &envs {
                if let Ok(iv) = unlifted.eval_interval(env, 64) {
                    let s = if iv.lo().is_positive() {
                        1i8
                    } else if iv.hi().is_negative() {
                        -1i8
                    } else {
                        continue;
                    };
                    if inferred == 0 {
                        inferred = s;
                    } else if inferred != s {
                        return 0;
                    }
                }
            }
            inferred
        })
        .collect()
}

fn is_poly_binding(e: &Expr) -> bool {
    e.denominators().is_empty() && !e.has_radicals() && !e.has_abs() && !e.has_transcendental()
}

fn collect_candidate_slots(target: &Expr, target_vars: &BTreeSet<String>, out: &mut Vec<Expr>) {
    fn walk(expr: &Expr, root: &Expr, target_vars: &BTreeSet<String>, out: &mut Vec<Expr>) {
        if out.len() >= MAX_CANDIDATE_SUBTERMS {
            return;
        }
        if expr != root
            && !matches!(expr, Expr::Num(_))
            && is_poly_binding(expr)
            && &expr.free_vars() == target_vars
            && !out.contains(expr)
        {
            out.push(expr.clone());
        }
        match expr {
            Expr::Num(_) | Expr::Var(_) => {}
            Expr::Neg(a) => walk(a, root, target_vars, out),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Pow(a, b) => {
                walk(a, root, target_vars, out);
                walk(b, root, target_vars, out);
            }
            Expr::Call(_, args) => {
                for a in args {
                    walk(a, root, target_vars, out);
                }
            }
        }
    }
    if target_vars.len() == 1
        && let Some(v) = target_vars.iter().next()
    {
        let ve = Expr::var(v);
        if target != &ve {
            out.push(ve);
        }
    }
    walk(target, target, target_vars, out);
}

fn collect_candidate_slot_pairs(
    target: &Expr,
    target_vars: &BTreeSet<String>,
    out: &mut Vec<(Expr, Expr)>,
) {
    if target_vars.len() < 2 {
        return;
    }
    let mut subterms: Vec<(Expr, BTreeSet<String>)> = Vec::new();
    if target_vars.len() == 2 {
        for v in target_vars {
            let mut s = BTreeSet::new();
            s.insert(v.clone());
            subterms.push((Expr::var(v), s));
        }
    }
    fn walk(
        expr: &Expr,
        root: &Expr,
        target_vars: &BTreeSet<String>,
        out: &mut Vec<(Expr, BTreeSet<String>)>,
    ) {
        if out.len() >= MAX_PAIR_SUBTERMS {
            return;
        }
        if expr != root && !matches!(expr, Expr::Num(_)) && is_poly_binding(expr) {
            let fv = expr.free_vars();
            if !fv.is_empty()
                && fv.len() < target_vars.len()
                && fv.is_subset(target_vars)
                && !out.iter().any(|(e, _)| e == expr)
            {
                out.push((expr.clone(), fv));
            }
        }
        match expr {
            Expr::Num(_) | Expr::Var(_) => {}
            Expr::Neg(a) => walk(a, root, target_vars, out),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Pow(a, b) => {
                walk(a, root, target_vars, out);
                walk(b, root, target_vars, out);
            }
            Expr::Call(_, args) => {
                for a in args {
                    walk(a, root, target_vars, out);
                }
            }
        }
    }
    walk(target, target, target_vars, &mut subterms);

    let needed = target_vars.len();
    for i in 0..subterms.len() {
        for j in (i + 1)..subterms.len() {
            if out.len() >= MAX_CANDIDATE_PAIRS {
                return;
            }
            let (ref ei, ref fvi) = subterms[i];
            let (ref ej, ref fvj) = subterms[j];
            if fvi.len() + fvj.len() == needed && fvi.is_disjoint(fvj) {
                out.push((ei.clone(), ej.clone()));
                if out.len() < MAX_CANDIDATE_PAIRS {
                    out.push((ej.clone(), ei.clone()));
                }
            }
        }
    }
}

fn collect_poly_radicands(expr: &Expr, limits: PolyLimits) -> BTreeMap<(Poly, u32), Expr> {
    fn walk(e: &Expr, limits: PolyLimits, out: &mut BTreeMap<(Poly, u32), Expr>) {
        match e {
            Expr::Num(_) | Expr::Var(_) => {}
            Expr::Neg(a) => walk(a, limits, out),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                walk(a, limits, out);
                walk(b, limits, out);
            }
            Expr::Pow(base, exp) => {
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && !r.is_integer()
                    && r.is_positive()
                    && let Some(deg) = r.denom().to_u32()
                    && let Ok(p) = Poly::from_expr(base, limits)
                {
                    out.entry((p, deg)).or_insert_with(|| (**base).clone());
                }
                walk(base, limits, out);
                walk(exp, limits, out);
            }
            Expr::Call(name, args) => {
                if name == "sqrt"
                    && args.len() == 1
                    && let Ok(p) = Poly::from_expr(&args[0], limits)
                {
                    out.entry((p, 2)).or_insert_with(|| args[0].clone());
                }
                for a in args {
                    walk(a, limits, out);
                }
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(expr, limits, &mut out);
    out
}

fn flatten_additive_terms(e: &Expr, scale: BigRational, out: &mut Vec<(BigRational, Expr)>) {
    if scale.is_zero() {
        return;
    }
    match e {
        Expr::Add(a, b) => {
            flatten_additive_terms(a, scale.clone(), out);
            flatten_additive_terms(b, scale, out);
        }
        Expr::Sub(a, b) => {
            flatten_additive_terms(a, scale.clone(), out);
            flatten_additive_terms(b, -scale, out);
        }
        Expr::Neg(a) => flatten_additive_terms(a, -scale, out),
        Expr::Num(r) => {
            let c = scale * r;
            if !c.is_zero() {
                out.push((c, Expr::int(1)));
            }
        }
        _ => out.push((scale, e.clone())),
    }
}

/// Peel a leading rational factor from a term expression, returning `(factor, core)`.
fn peel_rational_factor(e: &Expr) -> Option<(BigRational, Expr)> {
    match e {
        Expr::Neg(inner) => Some((-BigRational::one(), (**inner).clone())),
        Expr::Mul(a, b) => {
            if let Ok(k) = a.eval_rational(&BTreeMap::new())
                && !k.is_zero()
            {
                return Some((k, (**b).clone()));
            }
            if let Ok(k) = b.eval_rational(&BTreeMap::new())
                && !k.is_zero()
            {
                return Some((k, (**a).clone()));
            }
            None
        }
        Expr::Div(a, b) => {
            if let Ok(k) = b.eval_rational(&BTreeMap::new())
                && !k.is_zero()
            {
                return Some((k.recip(), (**a).clone()));
            }
            if let Expr::Mul(u, v) = a.as_ref() {
                if let Ok(k) = u.eval_rational(&BTreeMap::new())
                    && !k.is_zero()
                {
                    return Some((k, Expr::mk_div((**v).clone(), (**b).clone())));
                }
                if let Ok(k) = v.eval_rational(&BTreeMap::new())
                    && !k.is_zero()
                {
                    return Some((k, Expr::mk_div((**u).clone(), (**b).clone())));
                }
            }
            if let Ok(k) = a.eval_rational(&BTreeMap::new())
                && !k.is_zero()
                && !k.is_one()
            {
                return Some((k, Expr::mk_div(Expr::int(1), (**b).clone())));
            }
            None
        }
        _ => None,
    }
}

fn prove_sign_req(builder: &mut CertBuilder, expr: &Expr, req: SignReq) -> Option<Option<usize>> {
    match req {
        SignReq::Any => Some(None),
        SignReq::Pos => builder.prove_pos(expr).map(Some),
        SignReq::NonNeg => {
            if let Some(id) = builder.prove_nonneg(expr) {
                return Some(Some(id));
            }
            if let Expr::Pow(base, exp) = expr
                && let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r.is_integer()
                && r.is_positive()
                && let Some(k) = r.numer().to_u32()
                && k.is_multiple_of(2)
                && k <= 12
            {
                let half = Expr::mk_pow((**base).clone(), Expr::int(i64::from(k / 2)));
                if Poly::from_expr(&half, builder.limits).is_ok() {
                    let id = builder.push_step(L0Rule::SquareNonNeg(half));
                    return Some(Some(id));
                }
            }
            None
        }
    }
}

fn build_reduced_expr(items: &[(BigRational, Expr)]) -> Expr {
    let mut const_acc = BigRational::zero();
    let mut acc: Option<Expr> = None;

    for (c, expr) in items {
        if c.is_zero() {
            continue;
        }
        if expr.free_vars().is_empty()
            && !expr.has_radicals()
            && let Ok(val) = expr.eval_rational(&BTreeMap::new())
        {
            const_acc += c * val;
            continue;
        }
        let abs_c = c.abs();
        let scaled = if abs_c.is_one() {
            expr.clone()
        } else {
            Expr::mk_mul(Expr::Num(abs_c), expr.clone())
        };
        acc = Some(match (acc, c.is_negative()) {
            (None, false) => scaled,
            (None, true) => Expr::mk_neg(scaled),
            (Some(prev), false) => Expr::mk_add(prev, scaled),
            (Some(prev), true) => Expr::mk_sub(prev, scaled),
        });
    }

    if !const_acc.is_zero() {
        acc = Some(match (acc, const_acc.is_negative()) {
            (None, _) => Expr::Num(const_acc),
            (Some(prev), false) => Expr::mk_add(prev, Expr::Num(const_acc)),
            (Some(prev), true) => Expr::mk_sub(prev, Expr::Num(-const_acc)),
        });
    }

    acc.unwrap_or_else(|| Expr::int(0))
}

fn apply_radical_lifts_slice(expr: &Expr, lifts: &[RadicalLift]) -> Expr {
    let mut cur = expr.clone();
    for lift in lifts {
        cur = cur.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    cur
}

fn is_eq_step(cert: &ProofCert, problem: &Problem, mut step_idx: usize) -> bool {
    for _ in 0..=cert.steps.len() {
        let Some(rule) = cert.steps.get(step_idx) else {
            return false;
        };
        match rule {
            L0Rule::ConstZero | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => return true,
            L0Rule::Assume(i) => {
                return problem
                    .assumptions
                    .get(*i)
                    .is_some_and(|r| r.op == RelOp::Eq);
            }
            L0Rule::PolyIdentity { base: None, .. } => return true,
            L0Rule::PolyIdentity { base: Some(b), .. } => step_idx = *b,
            L0Rule::DivPosFactor { product_step, .. } => step_idx = *product_step,
            _ => return false,
        }
    }
    false
}

#[derive(Clone, Copy)]
enum AssumeMode<'a> {
    ProblemDirect,
    SignSteps(&'a [usize]),
}

struct CertComposer {
    builder: CertBuilder,
    used_vars: BTreeSet<String>,
    next_rad_idx: usize,
    rad_lifts_by_key: BTreeMap<(Expr, u32), (usize, String)>,
}

impl CertComposer {
    fn new(problem: &Problem, limits: PolyLimits) -> Self {
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let used_vars = problem.variables.iter().cloned().collect();
        Self {
            builder,
            used_vars,
            next_rad_idx: 0,
            rad_lifts_by_key: BTreeMap::new(),
        }
    }

    fn alloc_fresh_rad_var(&mut self) -> String {
        loop {
            let name = format!("_lb_r{}", self.next_rad_idx);
            self.next_rad_idx += 1;
            if self.used_vars.insert(name.clone()) {
                return name;
            }
        }
    }

    fn splice_cert(
        &mut self,
        cert: &ProofCert,
        var_subst: &Bindings,
        assume_mode: AssumeMode<'_>,
        guard_signs: Option<&[i8]>,
        rad_overrides: Option<&BTreeMap<(Poly, u32), Expr>>,
    ) -> Option<usize> {
        if cert.homogenization.is_some() || cert.case_split.is_some() {
            return None;
        }
        let mut local_subst = var_subst.clone();
        let mut lift_remap: Vec<usize> = Vec::with_capacity(cert.radical_lifts.len());
        let mut new_lift_patches: Vec<(usize, usize)> = Vec::new();

        for lift in &cert.radical_lifts {
            let mut new_rad = lift.radicand.substitute(&local_subst);
            if let Some(overrides) = rad_overrides
                && let Ok(rp) = Poly::from_expr(&new_rad, self.builder.limits)
                && let Some(target_rad) = overrides.get(&(rp, lift.degree))
            {
                new_rad = target_rad.clone();
            }
            let key = (new_rad.clone(), lift.degree);
            if let Some(&(existing_idx, ref existing_var)) = self.rad_lifts_by_key.get(&key) {
                local_subst.insert(lift.var.clone(), Expr::var(existing_var));
                lift_remap.push(existing_idx);
            } else {
                let fresh = self.alloc_fresh_rad_var();
                let new_idx = self.builder.radical_lifts.len();
                self.builder.radical_lifts.push(RadicalLift {
                    var: fresh.clone(),
                    radicand: new_rad,
                    nonneg_step: 0,
                    degree: lift.degree,
                });
                self.rad_lifts_by_key.insert(key, (new_idx, fresh.clone()));
                local_subst.insert(lift.var.clone(), Expr::var(fresh));
                lift_remap.push(new_idx);
                new_lift_patches.push((new_idx, lift.nonneg_step));
            }
        }

        let mut step_remap: Vec<usize> = Vec::with_capacity(cert.steps.len());
        for rule in &cert.steps {
            let mapped_id = match rule {
                L0Rule::Assume(i) => match assume_mode {
                    AssumeMode::ProblemDirect => self.builder.push_step(L0Rule::Assume(*i)),
                    AssumeMode::SignSteps(steps) => *steps.get(*i)?,
                },
                L0Rule::ConstPos(c) => self.builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => self.builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => self
                    .builder
                    .push_step(L0Rule::SquareNonNeg(e.substitute(&local_subst))),
                L0Rule::AddNonNeg(a, b) => self.builder.push_step(L0Rule::AddNonNeg(
                    *step_remap.get(*a)?,
                    *step_remap.get(*b)?,
                )),
                L0Rule::MulNonNeg(a, b) => self.builder.push_step(L0Rule::MulNonNeg(
                    *step_remap.get(*a)?,
                    *step_remap.get(*b)?,
                )),
                L0Rule::MulPos(a, b) => self
                    .builder
                    .push_step(L0Rule::MulPos(*step_remap.get(*a)?, *step_remap.get(*b)?)),
                L0Rule::WeakenGtToGe(a) => self
                    .builder
                    .push_step(L0Rule::WeakenGtToGe(*step_remap.get(*a)?)),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => {
                    let mapped_base = match base {
                        Some(b) => Some(*step_remap.get(*b)?),
                        None => None,
                    };
                    let mut mapped_ideal = Vec::with_capacity(ideal_terms.len());
                    for (coeff, eq_id) in ideal_terms {
                        mapped_ideal
                            .push((coeff.substitute(&local_subst), *step_remap.get(*eq_id)?));
                    }
                    self.builder.push_step(L0Rule::PolyIdentity {
                        target: target.substitute(&local_subst),
                        base: mapped_base,
                        ideal_terms: mapped_ideal,
                    })
                }
                L0Rule::InvertPos(a) => self
                    .builder
                    .push_step(L0Rule::InvertPos(*step_remap.get(*a)?)),
                L0Rule::InvertNeg(a) => self
                    .builder
                    .push_step(L0Rule::InvertNeg(*step_remap.get(*a)?)),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => self.builder.push_step(L0Rule::DivPosFactor {
                    product_step: *step_remap.get(*product_step)?,
                    pos_factor_step: *step_remap.get(*pos_factor_step)?,
                    quotient: quotient.substitute(&local_subst),
                }),
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg,
                    rhs_nonneg,
                    sq_diff,
                } => self.builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: *step_remap.get(*lhs_nonneg)?,
                    rhs_nonneg: *step_remap.get(*rhs_nonneg)?,
                    sq_diff: *step_remap.get(*sq_diff)?,
                }),
                L0Rule::RadicalNonNeg(idx) => self
                    .builder
                    .push_step(L0Rule::RadicalNonNeg(*lift_remap.get(*idx)?)),
                L0Rule::RadicalEq(idx) => self
                    .builder
                    .push_step(L0Rule::RadicalEq(*lift_remap.get(*idx)?)),
                L0Rule::HomogUnit => return None,
            };
            step_remap.push(mapped_id);
        }

        for (new_idx, old_nonneg) in new_lift_patches {
            self.builder.radical_lifts[new_idx].nonneg_step = *step_remap.get(old_nonneg)?;
        }

        for (i, (g_expr, g_step)) in cert.denom_guards.iter().enumerate() {
            let new_g_expr = g_expr.substitute(&local_subst);
            let new_g_step = *step_remap.get(*g_step)?;
            self.builder
                .denom_guards
                .push((new_g_expr.clone(), new_g_step));
            if let Some(signs) = guard_signs
                && let Some(&sign) = signs.get(i)
                && sign != 0
            {
                let lifted = apply_radical_lifts_slice(&new_g_expr, &self.builder.radical_lifts);
                if let Ok(p) = Poly::from_expr(&lifted, self.builder.limits) {
                    let pos_poly = if sign > 0 { p } else { p.neg() };
                    self.builder.pos_steps.entry(pos_poly).or_insert(new_g_step);
                }
            }
        }

        step_remap.get(cert.conclusion).copied()
    }
}

/// Exact positive-factor decomposition of a rational expression's denominator.
struct DenomFactors {
    sign: i8,
    const_part: BigRational,
    /// Map `positive_poly -> (multiplicity, pos_step_id)`.
    factors: BTreeMap<Poly, (usize, usize)>,
}

impl DenomFactors {
    fn one() -> Self {
        Self {
            sign: 1,
            const_part: BigRational::one(),
            factors: BTreeMap::new(),
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let mut factors = self.factors.clone();
        for (p, &(cnt, sid)) in &other.factors {
            factors
                .entry(p.clone())
                .and_modify(|(c, _)| *c += cnt)
                .or_insert((cnt, sid));
        }
        Self {
            sign: self.sign * other.sign,
            const_part: &self.const_part * &other.const_part,
            factors,
        }
    }

    fn pow(&self, exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        let sign = if self.sign < 0 && !exp.is_multiple_of(2) {
            -1
        } else {
            1
        };
        let mut const_part = BigRational::one();
        for _ in 0..exp {
            const_part *= &self.const_part;
        }
        let factors = self
            .factors
            .iter()
            .map(|(p, &(cnt, sid))| (p.clone(), (cnt * exp as usize, sid)))
            .collect();
        Self {
            sign,
            const_part,
            factors,
        }
    }

    fn to_signed_poly(&self, limits: PolyLimits) -> Option<Poly> {
        let signed_c = if self.sign < 0 {
            -self.const_part.clone()
        } else {
            self.const_part.clone()
        };
        let mut acc = Poly::constant(signed_c);
        for (p, &(cnt, _)) in &self.factors {
            for _ in 0..cnt {
                acc = acc.mul(p, limits).ok()?;
            }
        }
        Some(acc)
    }
}

fn decompose_poly_factor(
    expr: &Expr,
    poly: &Poly,
    builder: &mut CertBuilder,
    limits: PolyLimits,
) -> Option<DenomFactors> {
    if let Some(c) = poly.as_constant() {
        if c.is_zero() {
            return None;
        }
        return Some(DenomFactors {
            sign: if c.is_negative() { -1 } else { 1 },
            const_part: c.abs(),
            factors: BTreeMap::new(),
        });
    }
    if let Expr::Mul(a, b) = expr
        && let (Ok(pa), Ok(pb)) = (Poly::from_expr(a, limits), Poly::from_expr(b, limits))
        && let (Some(fa), Some(fb)) = (
            decompose_poly_factor(a, &pa, builder, limits),
            decompose_poly_factor(b, &pb, builder, limits),
        )
    {
        return Some(fa.mul(&fb));
    }
    if let Expr::Pow(base, exp) = expr
        && let Ok(r) = exp.eval_rational(&BTreeMap::new())
        && r.is_integer()
        && r.is_positive()
        && let Some(k) = r.numer().to_u32()
        && k <= 12
        && let Ok(pb) = Poly::from_expr(base, limits)
        && let Some(fb) = decompose_poly_factor(base, &pb, builder, limits)
    {
        return Some(fb.pow(k));
    }
    if let Some(&sid) = builder.pos_steps.get(poly) {
        let mut factors = BTreeMap::new();
        factors.insert(poly.clone(), (1, sid));
        return Some(DenomFactors {
            sign: 1,
            const_part: BigRational::one(),
            factors,
        });
    }
    let neg_poly = poly.neg();
    if let Some(&sid) = builder.pos_steps.get(&neg_poly) {
        let mut factors = BTreeMap::new();
        factors.insert(neg_poly, (1, sid));
        return Some(DenomFactors {
            sign: -1,
            const_part: BigRational::one(),
            factors,
        });
    }
    if let Some(sid) = builder.prove_pos(&poly.to_expr()) {
        let mut factors = BTreeMap::new();
        factors.insert(poly.clone(), (1, sid));
        return Some(DenomFactors {
            sign: 1,
            const_part: BigRational::one(),
            factors,
        });
    }
    if let Some(sid) = builder.prove_pos(&neg_poly.to_expr()) {
        let mut factors = BTreeMap::new();
        factors.insert(neg_poly, (1, sid));
        return Some(DenomFactors {
            sign: -1,
            const_part: BigRational::one(),
            factors,
        });
    }
    None
}

fn decompose_expr_denom_inner(
    expr: &Expr,
    builder: &mut CertBuilder,
    limits: PolyLimits,
) -> Option<DenomFactors> {
    match expr {
        Expr::Num(_) | Expr::Var(_) => Some(DenomFactors::one()),
        Expr::Neg(a) => decompose_expr_denom_inner(a, builder, limits),
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let (_, d1) = Poly::rational_from_expr(a, limits).ok()?;
            let (_, d2) = Poly::rational_from_expr(b, limits).ok()?;
            let f1 = decompose_expr_denom_inner(a, builder, limits)?;
            if d1 == d2 {
                Some(f1)
            } else {
                let f2 = decompose_expr_denom_inner(b, builder, limits)?;
                Some(f1.mul(&f2))
            }
        }
        Expr::Mul(a, b) => {
            let f1 = decompose_expr_denom_inner(a, builder, limits)?;
            let f2 = decompose_expr_denom_inner(b, builder, limits)?;
            Some(f1.mul(&f2))
        }
        Expr::Div(a, b) => {
            let f1 = decompose_expr_denom_inner(a, builder, limits)?;
            let (nb, db) = Poly::rational_from_expr(b, limits).ok()?;
            let fb = if db == Poly::one() {
                decompose_poly_factor(b, &nb, builder, limits)?
            } else {
                decompose_poly_factor(&nb.to_expr(), &nb, builder, limits)?
            };
            Some(f1.mul(&fb))
        }
        Expr::Pow(base, exp) => {
            let e_poly = Poly::from_expr(exp, limits).ok()?;
            let c = e_poly.as_constant()?;
            if !c.is_integer() {
                return None;
            }
            let k = c.numer().magnitude().to_u32()?;
            if k > 12 {
                return None;
            }
            if c.is_negative() {
                let (nb, db) = Poly::rational_from_expr(base, limits).ok()?;
                let fb = if db == Poly::one() {
                    decompose_poly_factor(base, &nb, builder, limits)?
                } else {
                    decompose_poly_factor(&nb.to_expr(), &nb, builder, limits)?
                };
                Some(fb.pow(k))
            } else {
                let fb = decompose_expr_denom_inner(base, builder, limits)?;
                Some(fb.pow(k))
            }
        }
        Expr::Call(_, _) => None,
    }
}

fn decompose_denom(
    lifted_expr: &Expr,
    expected_den: &Poly,
    builder: &mut CertBuilder,
    limits: PolyLimits,
) -> Option<DenomFactors> {
    let df = decompose_expr_denom_inner(lifted_expr, builder, limits)?;
    if df.to_signed_poly(limits).as_ref() == Some(expected_den) {
        Some(df)
    } else {
        None
    }
}

fn ensure_lifted_denoms_guarded(lifted: &Expr, builder: &mut CertBuilder) -> bool {
    for d in lifted.denominators() {
        let already = builder.denom_guards.iter().any(|(ge, _)| {
            let gl = apply_radical_lifts_slice(ge, &builder.radical_lifts);
            ge == &d
                || gl == d
                || (Poly::from_expr(&gl, builder.limits).ok()
                    == Poly::from_expr(&d, builder.limits).ok()
                    && Poly::from_expr(&d, builder.limits).is_ok())
        });
        if !already && builder.guard_denominator(&d).is_none() {
            return false;
        }
    }
    true
}

#[derive(Clone)]
struct MatchedRewrite {
    entry_idx: usize,
    eff_coeff: BigRational,
    matched_term: Expr,
    bound_expr: Expr,
    bindings: Vec<Expr>,
    tight_at_sym: bool,
    arity: usize,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct MatchScore {
    gap_rank: u8,
    gap_mag: BigRational,
    bound_cost: ExprCost,
    entry_idx: usize,
}

struct MatchCtx<'a> {
    problem: &'a Problem,
    sym_env: &'a BTreeMap<String, BigRational>,
    sign_probe: &'a mut Option<CertBuilder>,
    limits: PolyLimits,
}

fn eval_point_interval(expr: &Expr, env: &BTreeMap<String, BigRational>) -> Option<expr::Interval> {
    if let Ok(val) = expr.eval_rational(env) {
        return Some(expr::Interval::point(val));
    }
    let iv_env: BTreeMap<String, expr::Interval> = env
        .iter()
        .map(|(k, v)| (k.clone(), expr::Interval::point(v.clone())))
        .collect();
    expr.eval_interval(&iv_env, 64).ok()
}

fn exact_nth_root_rational(val: &BigRational, k: u32) -> Option<BigRational> {
    if k == 0 || k > 16 || !val.is_positive() {
        return None;
    }
    if k == 1 {
        return Some(val.clone());
    }
    let num_root = val.numer().nth_root(k);
    let den_root = val.denom().nth_root(k);
    let cand = BigRational::new(num_root, den_root);
    let mut pw = BigRational::one();
    for _ in 0..k {
        pw *= &cand;
    }
    (pw == *val).then_some(cand)
}

fn uniform_env(problem: &Problem, c: &BigRational) -> BTreeMap<String, BigRational> {
    problem
        .variables
        .iter()
        .map(|v| (v.clone(), c.clone()))
        .collect()
}

fn point_satisfies_assumptions(problem: &Problem, env: &BTreeMap<String, BigRational>) -> bool {
    for r in &problem.assumptions {
        let diff = Expr::mk_sub(r.lhs.clone(), r.rhs.clone());
        let ok = match r.op {
            RelOp::Eq => {
                if let Ok(v) = diff.eval_rational(env) {
                    v.is_zero()
                } else if let Some(iv) = eval_point_interval(&diff, env) {
                    iv.lo() == iv.hi() && iv.lo().is_zero()
                } else {
                    false
                }
            }
            RelOp::Ge => eval_point_interval(&diff, env).is_some_and(|iv| !iv.lo().is_negative()),
            RelOp::Gt => eval_point_interval(&diff, env).is_some_and(|iv| iv.lo().is_positive()),
            RelOp::Le => eval_point_interval(&diff, env).is_some_and(|iv| !iv.hi().is_positive()),
            RelOp::Lt => eval_point_interval(&diff, env).is_some_and(|iv| iv.hi().is_negative()),
            RelOp::Ne => eval_point_interval(&diff, env)
                .is_some_and(|iv| iv.lo().is_positive() || iv.hi().is_negative()),
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Infer a positive rational symmetric center `c > 0` in `O(|assumptions|)` by substituting
/// every problem variable with `t` into any `Eq` assumption (defaulting to `1`).
fn infer_symmetric_center(problem: &Problem, limits: PolyLimits) -> BigRational {
    let default_c = BigRational::one();
    if problem.variables.is_empty() {
        return default_c;
    }
    let var_to_t: Bindings = problem
        .variables
        .iter()
        .map(|v| (v.clone(), Expr::var(SYM_TEST_VAR)))
        .collect();
    let standard_centers = [
        BigRational::one(),
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::new(BigInt::from(1), BigInt::from(3)),
        BigRational::new(BigInt::from(1), BigInt::from(4)),
        BigRational::from_integer(BigInt::from(2)),
        BigRational::from_integer(BigInt::from(3)),
        BigRational::new(BigInt::from(2), BigInt::from(3)),
        BigRational::new(BigInt::from(3), BigInt::from(2)),
        BigRational::new(BigInt::from(1), BigInt::from(5)),
        BigRational::new(BigInt::from(1), BigInt::from(6)),
    ];

    let mut fallback: Option<BigRational> = None;
    for r in &problem.assumptions {
        if r.op != RelOp::Eq {
            continue;
        }
        let diff = Expr::mk_sub(r.lhs.substitute(&var_to_t), r.rhs.substitute(&var_to_t));
        let mut candidate: Option<BigRational> = None;

        if let Ok((num, den)) = Poly::rational_from_expr(&diff, limits) {
            if num.is_zero() {
                continue;
            }
            let mut coeffs: BTreeMap<u32, BigRational> = BTreeMap::new();
            let mut univariate = true;
            for (m, c) in num.terms() {
                if m.powers().len() > 1
                    || (m.powers().len() == 1 && !m.powers().contains_key(SYM_TEST_VAR))
                {
                    univariate = false;
                    break;
                }
                let deg = m.powers().get(SYM_TEST_VAR).copied().unwrap_or(0);
                coeffs
                    .entry(deg)
                    .and_modify(|acc| *acc += c)
                    .or_insert_with(|| c.clone());
            }
            coeffs.retain(|_, v| !v.is_zero());
            if univariate && !coeffs.is_empty() {
                let den_nonzero = |c: &BigRational| -> bool {
                    let mut env = BTreeMap::new();
                    env.insert(SYM_TEST_VAR.to_string(), c.clone());
                    den.eval_rational(&env).is_some_and(|v| !v.is_zero())
                };
                if let Some((&max_deg, hi_c)) = coeffs.iter().next_back() {
                    if max_deg == 1 {
                        let c0 = coeffs.get(&0).cloned().unwrap_or_else(BigRational::zero);
                        let root = -c0 / hi_c;
                        if root.is_positive() && den_nonzero(&root) {
                            candidate = Some(root);
                        }
                    } else if coeffs.len() == 2
                        && let Some(c0) = coeffs.get(&0)
                    {
                        let rhs = -c0 / hi_c;
                        if let Some(root) = exact_nth_root_rational(&rhs, max_deg)
                            && den_nonzero(&root)
                        {
                            candidate = Some(root);
                        }
                    }
                }
                if candidate.is_none() {
                    for sc in &standard_centers {
                        let mut env = BTreeMap::new();
                        env.insert(SYM_TEST_VAR.to_string(), sc.clone());
                        if num.eval_rational(&env).is_some_and(|v| v.is_zero()) && den_nonzero(sc) {
                            candidate = Some(sc.clone());
                            break;
                        }
                    }
                }
            }
        } else {
            for sc in &standard_centers {
                let mut env = BTreeMap::new();
                env.insert(SYM_TEST_VAR.to_string(), sc.clone());
                if let Some(iv) = eval_point_interval(&diff, &env)
                    && iv.lo() == iv.hi()
                    && iv.lo().is_zero()
                {
                    candidate = Some(sc.clone());
                    break;
                }
            }
        }

        if let Some(c) = candidate {
            if point_satisfies_assumptions(problem, &uniform_env(problem, &c)) {
                return c;
            }
            if fallback.is_none() {
                fallback = Some(c);
            }
        }
    }
    fallback.unwrap_or(default_c)
}

fn collect_feasible_probes(
    problem: &Problem,
    sym_c: &BigRational,
) -> Vec<BTreeMap<String, BigRational>> {
    let mut probes = Vec::with_capacity(3);
    let sym_env = uniform_env(problem, sym_c);
    if point_satisfies_assumptions(problem, &sym_env) {
        probes.push(sym_env);
    }

    let n = problem.variables.len();
    if n == 0 {
        return probes;
    }
    let two = BigRational::from_integer(BigInt::from(2));
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    let three_halves = BigRational::new(BigInt::from(3), BigInt::from(2));
    let third = BigRational::new(BigInt::from(1), BigInt::from(3));

    let has_eq = problem.assumptions.iter().any(|r| r.op == RelOp::Eq);
    let mut extra_candidates: Vec<BTreeMap<String, BigRational>> = Vec::new();
    if !has_eq {
        let mut p1 = uniform_env(problem, sym_c);
        p1.insert(problem.variables[0].clone(), sym_c * &two);
        extra_candidates.push(p1);

        let mut p2 = uniform_env(problem, sym_c);
        p2.insert(problem.variables[0].clone(), sym_c * &half);
        if n >= 2 {
            p2.insert(problem.variables[1].clone(), sym_c * &two);
        }
        extra_candidates.push(p2);

        let mut p3 = uniform_env(problem, &(sym_c * &third));
        p3.insert(problem.variables[0].clone(), sym_c * &half);
        extra_candidates.push(p3);
    } else if n >= 2 {
        let mut p_sum = uniform_env(problem, sym_c);
        p_sum.insert(problem.variables[0].clone(), sym_c * &three_halves);
        p_sum.insert(problem.variables[1].clone(), sym_c * &half);
        extra_candidates.push(p_sum);

        let mut p_prod = uniform_env(problem, sym_c);
        p_prod.insert(problem.variables[0].clone(), sym_c * &two);
        p_prod.insert(problem.variables[1].clone(), sym_c * &half);
        extra_candidates.push(p_prod);
    }

    let mut added_extra = 0usize;
    for cand in extra_candidates {
        if added_extra >= 2 {
            break;
        }
        if point_satisfies_assumptions(problem, &cand) {
            probes.push(cand);
            added_extra += 1;
        }
    }
    probes
}

fn reduced_passes_probes(reduced_lhs: &Expr, probes: &[BTreeMap<String, BigRational>]) -> bool {
    for probe in probes {
        if let Some(iv) = eval_point_interval(reduced_lhs, probe)
            && iv.hi().is_negative()
        {
            return false;
        }
    }
    true
}

#[derive(Default)]
struct LocalSolveStats {
    attempted: bool,
    term_hits: usize,
    arity1_term_hits: usize,
    arity2_term_hits: usize,
    used_arity2: bool,
}

impl LemmaBank {
    /// Load and independently replay all proved formula records from one or more JSONL files.
    pub fn load_files<P: AsRef<Path>>(paths: &[P]) -> Self {
        let mut bank = Self::default();
        let limits = PolyLimits::default();
        for path in paths {
            let Ok(file) = File::open(path) else { continue };
            for line in BufReader::new(file).lines().map_while(Result::ok) {
                let Ok(row) = serde_json::from_str::<ArchiveRow>(&line) else {
                    continue;
                };
                if row.level != EvidenceLevel::Proved {
                    continue;
                }
                let (ArchiveClaim::Formula(stmt), ArchiveEvidence::Proof(cert)) =
                    (row.source.claim, row.evidence)
                else {
                    continue;
                };
                if cert.check(&stmt).is_none() || cert.nodes.len() != 1 {
                    continue;
                }
                let Rule::L0(leaf) = &cert.nodes[0].rule else {
                    continue;
                };
                let Some(problem) = Goal::new(&stmt).and_then(|g| g.arithmetic()) else {
                    continue;
                };
                if problem.check_proof(leaf, limits).is_err() {
                    continue;
                }
                bank.local_index.index_verified(&problem, leaf);
                let idx = bank.entries.len();
                let op = problem.goal.op;
                let head = std::mem::discriminant(&problem.goal.lhs);
                let arity = problem.variables.len();
                let residual = gap_poly(&problem.goal, limits).map(|(_, p)| p);
                bank.by_head.entry((op, head)).or_default().push(idx);
                if let Some(ref p) = residual {
                    let sig = poly_signature(op, arity, p);
                    bank.by_sig.entry(sig).or_default().push(idx);
                }
                bank.entries.push(Entry {
                    problem,
                    leaf: *leaf.clone(),
                    residual,
                });
            }
        }
        bank
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Number of indexed 1-variable and 2-variable local-bound lemma orientations.
    pub fn local_len(&self) -> usize {
        self.local_index.len()
    }

    /// Number of indexed 2-variable local-bound lemma orientations.
    pub fn local_arity2_len(&self) -> usize {
        self.local_index.arity2_len()
    }

    pub fn solve(&self, problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
        let head = std::mem::discriminant(&problem.goal.lhs);
        let wildcard = std::mem::discriminant(&Expr::var("x"));
        for h in [head, wildcard] {
            if let Some(ids) = self.by_head.get(&(problem.goal.op, h)) {
                for &id in ids {
                    if let Some(c) = self.entries[id].apply_syntactic(problem, limits) {
                        return Some(c);
                    }
                }
            }
        }
        if problem.variables.len() <= 4
            && let Some((t_op, t_res)) = gap_poly(&problem.goal, limits)
        {
            let sig = poly_signature(t_op, problem.variables.len(), &t_res);
            if let Some(ids) = self.by_sig.get(&sig) {
                for &id in ids {
                    if let Some(c) = self.entries[id].apply_scaled_poly(problem, limits) {
                        return Some(c);
                    }
                }
            }
        }
        None
    }

    /// Compositional 1-variable and 2-variable local-lemma rewriting for root additive inequalities.
    /// Guards against recursion via `IN_LOCAL_REWRITE`, tests up to two reduced problems (each
    /// capped at `min(timeout / 5, 1200 ms)` when `timeout > 0`), inlines and alpha-renames all
    /// matched lemma proofs, and replays every composed certificate independently through
    /// `verify::verify_proof`.
    pub fn solve_local(
        &self,
        problem: &Problem,
        strategy: &dyn Strategy,
        config: &ProverConfig,
        limits: PolyLimits,
    ) -> Option<ProofCert> {
        self.solve_local_with_stats(problem, strategy, config, limits)
            .0
    }

    #[allow(clippy::too_many_arguments)]
    fn score_bucket_matches(
        &self,
        coeff: &BigRational,
        term: &Expr,
        term_cost: ExprCost,
        term_iv: Option<&expr::Interval>,
        coeff_iv: &expr::Interval,
        dir: BoundDir,
        slots: &[&Expr],
        ctx: &mut MatchCtx<'_>,
        out: &mut Vec<(MatchScore, MatchedRewrite)>,
    ) {
        let Some(shape) = ShapeKey::from_target_slots(term, slots) else {
            return;
        };
        let Some(bucket) = self.local_index.buckets.get(&(dir, shape)) else {
            return;
        };
        let arity = slots.len();
        let sym_skip = arity == 2 && slots[0].to_string() > slots[1].to_string();
        for &entry_idx in bucket {
            let entry = &self.local_index.entries[entry_idx];
            if entry.vars.len() != arity || (entry.symmetric && sym_skip) {
                continue;
            }
            let mut subst = Bindings::new();
            for (v, s) in entry.vars.iter().zip(slots.iter()) {
                subst.insert(v.clone(), (*s).clone());
            }
            let bound_inst = entry.bound.substitute(&subst);
            let bound_cost = expr_cost(&bound_inst);
            if bound_cost >= term_cost {
                continue;
            }
            let mut signs_ok = true;
            for (&slot_expr, &req) in slots.iter().zip(entry.var_sign_reqs.iter()) {
                if req != SignReq::Any {
                    let probe = ctx.sign_probe.get_or_insert_with(|| {
                        let mut b = CertBuilder::new(ctx.limits);
                        b.seed_assumptions(ctx.problem);
                        b
                    });
                    if prove_sign_req(probe, slot_expr, req).is_none() {
                        signs_ok = false;
                        break;
                    }
                }
            }
            if !signs_ok {
                continue;
            }
            let (gap_rank, gap_mag, tight_at_sym) =
                match (term_iv, eval_point_interval(&bound_inst, ctx.sym_env)) {
                    (Some(t_iv), Some(b_iv)) => {
                        let loss = coeff_iv.mul(&t_iv.sub(&b_iv));
                        if loss.hi().is_negative() {
                            (3u8, loss.hi().abs(), false)
                        } else if loss.lo().is_zero() && loss.hi().is_zero() {
                            (0u8, BigRational::zero(), true)
                        } else {
                            (1u8, loss.hi().abs(), false)
                        }
                    }
                    _ => (2u8, BigRational::zero(), false),
                };
            out.push((
                MatchScore {
                    gap_rank,
                    gap_mag,
                    bound_cost,
                    entry_idx,
                },
                MatchedRewrite {
                    entry_idx,
                    eff_coeff: coeff.clone(),
                    matched_term: term.clone(),
                    bound_expr: bound_inst,
                    bindings: slots.iter().map(|s| (*s).clone()).collect(),
                    tight_at_sym,
                    arity,
                },
            ));
        }
    }

    fn collect_term_matches(
        &self,
        coeff: &BigRational,
        term: &Expr,
        ctx: &mut MatchCtx<'_>,
        out: &mut Vec<(MatchScore, MatchedRewrite)>,
    ) {
        if ast_size(term) > MAX_LOCAL_AST_SIZE {
            return;
        }
        let target_vars = term.free_vars();
        if target_vars.is_empty() {
            return;
        }
        let dir = if coeff.is_positive() {
            BoundDir::Ge
        } else if coeff.is_negative() {
            BoundDir::Le
        } else {
            return;
        };
        let term_cost = expr_cost(term);
        let term_iv = eval_point_interval(term, ctx.sym_env);
        let coeff_iv = expr::Interval::point(coeff.clone());

        // 1-variable slot matching.
        let mut slots = Vec::new();
        collect_candidate_slots(term, &target_vars, &mut slots);
        for slot in &slots {
            self.score_bucket_matches(
                coeff,
                term,
                term_cost,
                term_iv.as_ref(),
                &coeff_iv,
                dir,
                &[slot],
                ctx,
                out,
            );
        }

        // 2-variable slot-pair matching.
        if self.local_index.arity2_len() > 0 && target_vars.len() >= 2 {
            let mut pairs = Vec::new();
            collect_candidate_slot_pairs(term, &target_vars, &mut pairs);
            for (s0, s1) in &pairs {
                self.score_bucket_matches(
                    coeff,
                    term,
                    term_cost,
                    term_iv.as_ref(),
                    &coeff_iv,
                    dir,
                    &[s0, s1],
                    ctx,
                    out,
                );
            }
        }
    }

    fn match_term_ranked(
        &self,
        coeff: &BigRational,
        term: &Expr,
        ctx: &mut MatchCtx<'_>,
    ) -> Vec<MatchedRewrite> {
        let mut scored = Vec::new();
        self.collect_term_matches(coeff, term, ctx, &mut scored);
        if let Some((factor, core)) = peel_rational_factor(term) {
            let eff = coeff * factor;
            self.collect_term_matches(&eff, &core, ctx, &mut scored);
        }
        scored.sort_by(|a, b| a.0.cmp(&b.0));
        let mut best: Vec<MatchedRewrite> = Vec::with_capacity(MAX_LOCAL_CANDIDATES);
        for (_, rw) in scored {
            if !best
                .iter()
                .any(|prev| prev.eff_coeff == rw.eff_coeff && prev.bound_expr == rw.bound_expr)
            {
                best.push(rw);
                if best.len() >= MAX_LOCAL_CANDIDATES {
                    break;
                }
            }
        }
        best
    }

    fn solve_local_with_stats(
        &self,
        problem: &Problem,
        strategy: &dyn Strategy,
        config: &ProverConfig,
        limits: PolyLimits,
    ) -> (Option<ProofCert>, LocalSolveStats) {
        let mut stats = LocalSolveStats::default();
        if self.local_index.is_empty() {
            return (None, stats);
        }
        let Some(_guard) = LocalRewriteGuard::enter() else {
            return (None, stats);
        };
        if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
            || problem.goal.lhs.has_abs()
            || problem.goal.rhs.has_abs()
            || problem.goal.lhs.has_transcendental()
            || problem.goal.rhs.has_transcendental()
        {
            return (None, stats);
        }

        // Flatten gap `G >= 0` (`lhs - rhs` for `Ge`, `rhs - lhs` for `Le`) in O(|AST|).
        let mut terms: Vec<(BigRational, Expr)> = Vec::new();
        match problem.goal.op {
            RelOp::Ge => {
                flatten_additive_terms(&problem.goal.lhs, BigRational::one(), &mut terms);
                flatten_additive_terms(&problem.goal.rhs, -BigRational::one(), &mut terms);
            }
            RelOp::Le => {
                flatten_additive_terms(&problem.goal.rhs, BigRational::one(), &mut terms);
                flatten_additive_terms(&problem.goal.lhs, -BigRational::one(), &mut terms);
            }
            _ => return (None, stats),
        }
        if terms.len() < 2 {
            return (None, stats);
        }

        let sym_c = infer_symmetric_center(problem, limits);
        let sym_env = uniform_env(problem, &sym_c);
        let probes = collect_feasible_probes(problem, &sym_c);

        let mut sign_probe: Option<CertBuilder> = None;
        let mut term_matches: Vec<Vec<MatchedRewrite>> = Vec::with_capacity(terms.len());
        let mut has_tight = false;
        let mut has_loose = false;
        let mut has_alt = false;

        let mut match_ctx = MatchCtx {
            problem,
            sym_env: &sym_env,
            sign_probe: &mut sign_probe,
            limits,
        };
        for (c, t) in &terms {
            let ranked = self.match_term_ranked(c, t, &mut match_ctx);
            if let Some(first) = ranked.first() {
                stats.term_hits += 1;
                if first.arity == 2 {
                    stats.arity2_term_hits += 1;
                } else {
                    stats.arity1_term_hits += 1;
                }
                if first.tight_at_sym {
                    has_tight = true;
                } else {
                    has_loose = true;
                }
                if ranked.len() >= 2 {
                    has_alt = true;
                }
            }
            term_matches.push(ranked);
        }

        if stats.term_hits == 0 || crate::search::deadline_exceeded() {
            return (None, stats);
        }
        stats.attempted = true;

        // Build up to 3 candidate plans, deduplicate, pre-filter at exact feasible rational
        // probes, and run `strategy.solve` on at most `MAX_LOCAL_CANDIDATES` (= 2) plans.
        let mut plans: Vec<Vec<Option<MatchedRewrite>>> = Vec::with_capacity(3);
        plans.push(term_matches.iter().map(|v| v.first().cloned()).collect());
        if has_tight && has_loose {
            plans.push(
                term_matches
                    .iter()
                    .map(|v| v.first().filter(|m| m.tight_at_sym).cloned())
                    .collect(),
            );
        }
        if has_alt {
            plans.push(
                term_matches
                    .iter()
                    .map(|v| v.get(1).or_else(|| v.first()).cloned())
                    .collect(),
            );
        }

        let mut seen_reduced: Vec<Expr> = Vec::with_capacity(3);
        let mut tried_solves = 0usize;

        for rewrites in plans {
            if tried_solves >= MAX_LOCAL_CANDIDATES || crate::search::deadline_exceeded() {
                break;
            }
            if !rewrites.iter().any(Option::is_some) {
                continue;
            }
            let reduced_terms: Vec<(BigRational, Expr)> = terms
                .iter()
                .zip(rewrites.iter())
                .map(|((c, t), rw)| match rw {
                    Some(m) => (m.eff_coeff.clone(), m.bound_expr.clone()),
                    None => (c.clone(), t.clone()),
                })
                .collect();
            let reduced_lhs = build_reduced_expr(&reduced_terms);
            if seen_reduced.contains(&reduced_lhs) {
                continue;
            }
            seen_reduced.push(reduced_lhs.clone());

            if !reduced_passes_probes(&reduced_lhs, &probes) {
                continue;
            }

            tried_solves += 1;
            let reduced_problem = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: reduced_lhs,
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };

            let (sub_cfg, _sub_deadline) = if config.timeout > 0 {
                let cap = (Duration::from_secs(config.timeout) / 5)
                    .min(Duration::from_millis(1200))
                    .max(Duration::from_millis(100));
                let mut cfg = config.clone();
                cfg.timeout = u64::try_from(cap.as_millis().div_ceil(1000))
                    .unwrap_or(1)
                    .max(1);
                (cfg, Some(crate::search::DeadlineGuard::enter_duration(cap)))
            } else {
                (config.clone(), None)
            };

            let reduced_cert = match strategy.solve(&reduced_problem, &sub_cfg) {
                SolveOutcome::Proved(c) if c.homogenization.is_none() && c.case_split.is_none() => {
                    c
                }
                SolveOutcome::Proved(_) => {
                    // Fallback without homogenization/case-split so composition stays pure flat L0.
                    let Some(c) = crate::sos::prove_inequality_sos_no_homog(
                        &reduced_problem,
                        sub_cfg.max_multiplier_degree,
                        sub_cfg.max_sos_degree,
                        sub_cfg.max_sos_vars,
                        limits,
                    )
                    .filter(|c| c.homogenization.is_none() && c.case_split.is_none()) else {
                        continue;
                    };
                    c
                }
                _ => continue,
            };

            if let Some(cert) = self.compose_local_proof(
                problem,
                &reduced_problem,
                &reduced_cert,
                &rewrites,
                limits,
            ) {
                stats.used_arity2 = rewrites.iter().flatten().any(|rw| rw.arity == 2);
                return (Some(cert), stats);
            }
        }

        (None, stats)
    }

    fn compose_local_proof(
        &self,
        problem: &Problem,
        reduced_problem: &Problem,
        reduced_cert: &ProofCert,
        rewrites: &[Option<MatchedRewrite>],
        limits: PolyLimits,
    ) -> Option<ProofCert> {
        let mut composer = CertComposer::new(problem, limits);

        // 1. Splice all matched 1-variable and 2-variable local lemma certificates with fresh radical vars.
        struct SplicedTerm {
            entry_idx: usize,
            matched_term: Expr,
            bound_expr: Expr,
            abs_coeff: BigRational,
            concl_step: usize,
            concl_is_eq: bool,
        }
        let mut spliced_terms: Vec<SplicedTerm> = Vec::new();
        for rw in rewrites.iter().flatten() {
            let entry = &self.local_index.entries[rw.entry_idx];
            if entry.vars.len() != rw.bindings.len() {
                return None;
            }
            let mut sign_steps = Vec::with_capacity(entry.assume_specs.len());
            for spec in &entry.assume_specs {
                let b_expr = rw.bindings.get(spec.var_slot)?;
                let sid = prove_sign_req(&mut composer.builder, b_expr, spec.req)??;
                sign_steps.push(sid);
            }
            let mut subst = Bindings::new();
            for (v, b) in entry.vars.iter().zip(rw.bindings.iter()) {
                subst.insert(v.clone(), b.clone());
            }
            let term_rads = collect_poly_radicands(&rw.matched_term, limits);
            let rad_overrides = (!term_rads.is_empty()).then_some(&term_rads);
            let concl_step = composer.splice_cert(
                &entry.leaf,
                &subst,
                AssumeMode::SignSteps(&sign_steps),
                Some(&entry.guard_signs),
                rad_overrides,
            )?;
            let concl_is_eq = is_eq_step(&entry.leaf, &entry.problem, entry.leaf.conclusion);
            spliced_terms.push(SplicedTerm {
                entry_idx: rw.entry_idx,
                matched_term: rw.matched_term.clone(),
                bound_expr: rw.bound_expr.clone(),
                abs_coeff: rw.eff_coeff.abs(),
                concl_step,
                concl_is_eq,
            });
        }

        // 2. Splice the reduced proof certificate.
        let red_step_raw = composer.splice_cert(
            reduced_cert,
            &Bindings::new(),
            AssumeMode::ProblemDirect,
            None,
            None,
        )?;
        let red_is_eq = is_eq_step(reduced_cert, reduced_problem, reduced_cert.conclusion);

        // 3. Guard any remaining unguarded denominators of the original goal.
        let goal_lhs_lifted =
            apply_radical_lifts_slice(&problem.goal.lhs, &composer.builder.radical_lifts);
        let goal_rhs_lifted =
            apply_radical_lifts_slice(&problem.goal.rhs, &composer.builder.radical_lifts);
        if !ensure_lifted_denoms_guarded(&goal_lhs_lifted, &mut composer.builder)
            || !ensure_lifted_denoms_guarded(&goal_rhs_lifted, &mut composer.builder)
        {
            return None;
        }

        // 4. Compute exact numerator and positive denominator decomposition of original goal.
        let (n_gl, d_gl) = Poly::rational_from_expr(&goal_lhs_lifted, limits).ok()?;
        let (n_gr, d_gr) = Poly::rational_from_expr(&goal_rhs_lifted, limits).ok()?;
        let f_gl = decompose_denom(&goal_lhs_lifted, &d_gl, &mut composer.builder, limits)?;
        let f_gr = decompose_denom(&goal_rhs_lifted, &d_gr, &mut composer.builder, limits)?;
        let goal_den = f_gl.mul(&f_gr);
        let raw_goal = n_gl
            .mul(&d_gr, limits)
            .ok()?
            .sub(&n_gr.mul(&d_gl, limits).ok()?, limits)
            .ok()?;
        let signed_goal = if goal_den.sign < 0 {
            raw_goal.neg()
        } else {
            raw_goal
        };
        let p_goal = match problem.goal.op {
            RelOp::Ge => signed_goal,
            RelOp::Le => signed_goal.neg(),
            _ => return None,
        };

        // Helper to promote a `Fact::Eq(p)` step to `Fact::Ge(p)` so `MulNonNeg`/`AddNonNeg` accept it.
        let promote_eq_to_ge = |builder: &mut CertBuilder, step: usize, poly: &Poly| -> usize {
            let sq0 = builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
            builder.push_step(L0Rule::PolyIdentity {
                target: poly.to_expr(),
                base: Some(sq0),
                ideal_terms: vec![(Expr::int(1), step)],
            })
        };

        // 5. Collect non-zero summands `(poly, denom_factors, ge_step, abs_coeff)`.
        struct Summand {
            poly: Poly,
            den: DenomFactors,
            step: usize,
            abs_coeff: BigRational,
        }
        let mut summands: Vec<Summand> = Vec::new();

        // 5a. Reduced goal summand.
        let red_lhs_lifted =
            apply_radical_lifts_slice(&reduced_problem.goal.lhs, &composer.builder.radical_lifts);
        let (n_r, d_r) = Poly::rational_from_expr(&red_lhs_lifted, limits).ok()?;
        if !n_r.is_zero() {
            let f_r = decompose_denom(&red_lhs_lifted, &d_r, &mut composer.builder, limits)?;
            let p_r = if f_r.sign < 0 { n_r.neg() } else { n_r };
            let step_r = if red_is_eq {
                promote_eq_to_ge(&mut composer.builder, red_step_raw, &p_r)
            } else {
                red_step_raw
            };
            summands.push(Summand {
                poly: p_r,
                den: f_r,
                step: step_r,
                abs_coeff: BigRational::one(),
            });
        }

        // 5b. Matched local-lemma summands.
        for st in &spliced_terms {
            let entry = &self.local_index.entries[st.entry_idx];
            let (l_sub, r_sub) = match entry.dir {
                BoundDir::Ge => (&st.matched_term, &st.bound_expr),
                BoundDir::Le => (&st.bound_expr, &st.matched_term),
            };
            let l_lifted = apply_radical_lifts_slice(l_sub, &composer.builder.radical_lifts);
            let r_lifted = apply_radical_lifts_slice(r_sub, &composer.builder.radical_lifts);
            let (n1, d1) = Poly::rational_from_expr(&l_lifted, limits).ok()?;
            let (n2, d2) = Poly::rational_from_expr(&r_lifted, limits).ok()?;
            let f1 = decompose_denom(&l_lifted, &d1, &mut composer.builder, limits)?;
            let f2 = decompose_denom(&r_lifted, &d2, &mut composer.builder, limits)?;
            let term_den = f1.mul(&f2);
            let raw_t = n1
                .mul(&d2, limits)
                .ok()?
                .sub(&n2.mul(&d1, limits).ok()?, limits)
                .ok()?;
            let p_t = if term_den.sign < 0 {
                raw_t.neg()
            } else {
                raw_t
            };
            if !p_t.is_zero() {
                let step_t = if st.concl_is_eq {
                    promote_eq_to_ge(&mut composer.builder, st.concl_step, &p_t)
                } else {
                    st.concl_step
                };
                summands.push(Summand {
                    poly: p_t,
                    den: term_den,
                    step: step_t,
                    abs_coeff: st.abs_coeff.clone(),
                });
            }
        }

        if summands.is_empty() {
            if !p_goal.is_zero() {
                return None;
            }
            let concl = composer.builder.push_step(L0Rule::ConstZero);
            let composed = composer.builder.finish(concl);
            verify_proof(problem, &composed, limits).ok()?;
            return Some(composed);
        }

        // 6. Factor-multiset LCM across goal denominator and all summand denominators.
        let mut lcm_factors: BTreeMap<Poly, (usize, usize)> = goal_den.factors.clone();
        for s in &summands {
            for (fp, &(cnt, sid)) in &s.den.factors {
                lcm_factors
                    .entry(fp.clone())
                    .and_modify(|(max_c, _)| {
                        if cnt > *max_c {
                            *max_c = cnt;
                        }
                    })
                    .or_insert((cnt, sid));
            }
        }

        // 7. Scale each summand by its positive rational and polynomial cofactors and sum.
        let mut acc_step: Option<usize> = None;
        let mut acc_poly = Poly::zero();

        for s in &summands {
            let rat_scale = (&goal_den.const_part * &s.abs_coeff) / &s.den.const_part;
            if !rat_scale.is_positive() {
                return None;
            }
            let mut cur_step = s.step;
            let mut cur_poly = s.poly.clone();
            if !rat_scale.is_one() {
                let c_step = composer
                    .builder
                    .push_step(L0Rule::ConstPos(rat_scale.clone()));
                cur_step = composer
                    .builder
                    .push_step(L0Rule::MulNonNeg(c_step, cur_step));
                cur_poly = cur_poly.scale(&rat_scale);
            }
            for (fp, &(lcm_cnt, fac_pos_step)) in &lcm_factors {
                let have = s.den.factors.get(fp).map_or(0, |(c, _)| *c);
                for _ in 0..lcm_cnt.saturating_sub(have) {
                    cur_step = composer
                        .builder
                        .push_step(L0Rule::MulNonNeg(fac_pos_step, cur_step));
                    cur_poly = cur_poly.mul(fp, limits).ok()?;
                }
            }
            acc_poly = acc_poly.add(&cur_poly, limits).ok()?;
            acc_step = Some(match acc_step {
                None => cur_step,
                Some(prev) => composer
                    .builder
                    .push_step(L0Rule::AddNonNeg(prev, cur_step)),
            });
        }

        let sum_step = acc_step?;

        // 8. Cancel any extra positive denominator factors introduced by local bounds.
        let mut extra_poly = Poly::one();
        let mut extra_pos_step: Option<usize> = None;
        for (fp, &(lcm_cnt, fac_pos_step)) in &lcm_factors {
            let goal_cnt = goal_den.factors.get(fp).map_or(0, |(c, _)| *c);
            for _ in 0..lcm_cnt.saturating_sub(goal_cnt) {
                extra_poly = extra_poly.mul(fp, limits).ok()?;
                extra_pos_step = Some(match extra_pos_step {
                    None => fac_pos_step,
                    Some(prev) => composer
                        .builder
                        .push_step(L0Rule::MulPos(prev, fac_pos_step)),
                });
            }
        }

        let concl = if let Some(m_pos) = extra_pos_step {
            let expected = p_goal.mul(&extra_poly, limits).ok()?;
            if expected != acc_poly {
                return None;
            }
            composer.builder.push_step(L0Rule::DivPosFactor {
                product_step: sum_step,
                pos_factor_step: m_pos,
                quotient: p_goal.to_expr(),
            })
        } else {
            if acc_poly != p_goal {
                return None;
            }
            composer.builder.push_step(L0Rule::PolyIdentity {
                target: p_goal.to_expr(),
                base: Some(sum_step),
                ideal_terms: vec![],
            })
        };

        let composed = composer.builder.finish(concl);
        verify_proof(problem, &composed, limits).ok()?;
        Some(composed)
    }
}

impl crate::engine::Theory for LemmaBank {
    fn propose(&self, g: &Goal, out: &mut Vec<crate::engine::Action>) {
        if g.context.variables().iter().any(|(_, t)| *t != Sort::Real)
            || !matches!(g.target, Formula::Atom(_))
        {
            return;
        }
        let Some(p) = g.arithmetic() else { return };
        if let Some(c) = self.solve(&p, PolyLimits::default()) {
            out.push(crate::engine::Action::Logic(Rule::L0(Box::new(c))));
        }
    }
}

fn global_bank() -> Option<&'static LemmaBank> {
    static BANK: OnceLock<Option<LemmaBank>> = OnceLock::new();
    BANK.get_or_init(|| {
        let raw = std::env::var("GENESIS_LEMMAS").ok()?;
        let paths: Vec<&str> = raw.split(':').filter(|s| !s.is_empty()).collect();
        if paths.is_empty() {
            return None;
        }
        let bank = LemmaBank::load_files(&paths);
        (!bank.is_empty()).then_some(bank)
    })
    .as_ref()
}

fn local_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        !matches!(
            std::env::var("GENESIS_LEMMAS_LOCAL").as_deref(),
            Ok("0" | "false" | "off")
        )
    })
}

/// Optional named prover tactic backed by `GENESIS_LEMMAS`.
pub fn try_prove(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let bank = global_bank()?;
    let cert = bank.solve(problem, limits)?;
    HITS.fetch_add(1, Ordering::Relaxed);
    log_stats_event("whole_hit", problem, 0, 0, 0, false);
    Some(cert)
}

/// Root-only compositional 1-variable and 2-variable local-lemma rewriting tactic backed by
/// `GENESIS_LEMMAS`. Returns `None` in `O(1)` when `GENESIS_LEMMAS` is unset,
/// `GENESIS_LEMMAS_LOCAL=0`, `LocalIndex` is empty, or recursion is active.
pub fn try_prove_local(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !local_enabled() {
        return None;
    }
    let bank = global_bank()?;
    if bank.local_index.is_empty() || IN_LOCAL_REWRITE.with(Cell::get) {
        return None;
    }
    let (cert, stats) = bank.solve_local_with_stats(problem, strategy, config, limits);
    if stats.attempted {
        LOCAL_ATTEMPTS.fetch_add(1, Ordering::Relaxed);
    }
    if stats.term_hits > 0 {
        LOCAL_TERM_HITS.fetch_add(stats.term_hits, Ordering::Relaxed);
    }
    if stats.arity2_term_hits > 0 {
        LOCAL_ARITY2_TERM_HITS.fetch_add(stats.arity2_term_hits, Ordering::Relaxed);
    }
    if let Some(cert) = cert {
        LOCAL_HITS.fetch_add(1, Ordering::Relaxed);
        if stats.used_arity2 {
            LOCAL_ARITY2_HITS.fetch_add(1, Ordering::Relaxed);
        }
        log_stats_event(
            "local_hit",
            problem,
            stats.term_hits,
            stats.arity1_term_hits,
            stats.arity2_term_hits,
            stats.used_arity2,
        );
        return Some(cert);
    }
    if stats.attempted {
        log_stats_event(
            "local_attempt",
            problem,
            stats.term_hits,
            stats.arity1_term_hits,
            stats.arity2_term_hits,
            false,
        );
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;

    #[test]
    fn infer_symmetric_center_common_constraints() -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        let make =
            |vars: &[&str], eq: Option<&str>| -> Result<Problem, Box<dyn std::error::Error>> {
                let mut assumptions: Vec<Relation> = vars
                    .iter()
                    .map(|v| parse_relation(&format!("{v} > 0")))
                    .collect::<Result<_, _>>()?;
                if let Some(e) = eq {
                    assumptions.push(parse_relation(e)?);
                }
                Ok(Problem {
                    variables: vars.iter().map(|s| (*s).to_string()).collect(),
                    assumptions,
                    goal: parse_relation("a >= 0")?,
                })
            };

        assert_eq!(
            infer_symmetric_center(&make(&["a", "b", "c"], Some("a + b + c = 1"))?, limits),
            BigRational::new(BigInt::from(1), BigInt::from(3))
        );
        assert_eq!(
            infer_symmetric_center(&make(&["a", "b", "c"], Some("a + b + c = 3"))?, limits),
            BigRational::one()
        );
        assert_eq!(
            infer_symmetric_center(
                &make(&["a", "b", "c", "d"], Some("a + b + c + d = 1"))?,
                limits
            ),
            BigRational::new(BigInt::from(1), BigInt::from(4))
        );
        assert_eq!(
            infer_symmetric_center(&make(&["a", "b", "c"], Some("a * b * c = 1"))?, limits),
            BigRational::one()
        );
        assert_eq!(
            infer_symmetric_center(&make(&["a", "b", "c"], None)?, limits),
            BigRational::one()
        );
        Ok(())
    }

    #[test]
    fn probe_prefilter_rejects_negative_reduced_goal() -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        let p_simplex = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("a + b + c >= 1")?,
        };
        let sym_c = infer_symmetric_center(&p_simplex, limits);
        let probes = collect_feasible_probes(&p_simplex, &sym_c);
        assert!(!probes.is_empty());
        // `a + b + c - 2 = -1 < 0` at `(1/3, 1/3, 1/3)` must be rejected immediately.
        assert!(!reduced_passes_probes(
            &expr::parse("a + b + c - 2")?,
            &probes
        ));
        // `a + b + c - 1 = 0 >= 0` must pass.
        assert!(reduced_passes_probes(
            &expr::parse("a + b + c - 1")?,
            &probes
        ));
        Ok(())
    }

    fn mk_recip_tangent_lemma(
        goal_str: &str,
        sq_str: &str,
        target_str: &str,
    ) -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["x".into()],
            assumptions: vec![parse_relation("x > 0")?],
            goal: parse_relation(goal_str)?,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),
                L0Rule::SquareNonNeg(expr::parse(sq_str)?),
                L0Rule::PolyIdentity {
                    target: expr::parse(target_str)?,
                    base: Some(1),
                    ideal_terms: vec![],
                },
            ],
            denom_guards: vec![(expr::parse("x")?, 0)],
            conclusion: 2,
        };
        verify_proof(&problem, &cert, PolyLimits::default())?;
        Ok((problem, cert))
    }

    #[test]
    fn multicenter_selects_exact_third_tangent_and_prefilter_skips_solve()
    -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        let (p1, c1) = mk_recip_tangent_lemma("1 / x >= 2 - x", "x - 1", "1 - x * (2 - x)")?;
        let (p3, c3) =
            mk_recip_tangent_lemma("1 / x >= 6 - 9 * x", "3 * x - 1", "1 - x * (6 - 9 * x)")?;

        let target = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("1 / a + 1 / b + 1 / c >= 9")?,
        };

        // 1. With ONLY the x0=1 lemma, reduced goal evaluates to -4 < 0 at (1/3,1/3,1/3),
        //    so the pre-filter MUST reject before calling `strategy.solve`.
        struct SpyStrategy(AtomicUsize);
        impl Strategy for SpyStrategy {
            fn name(&self) -> &'static str {
                "spy"
            }
            fn solve(&self, _problem: &Problem, _config: &ProverConfig) -> SolveOutcome {
                self.0.fetch_add(1, Ordering::Relaxed);
                SolveOutcome::Unknown {
                    reason: "spy".into(),
                }
            }
        }
        let mut bank_only_1 = LemmaBank::default();
        bank_only_1.local_index.index_verified(&p1, &c1);
        let spy = SpyStrategy(AtomicUsize::new(0));
        assert!(
            bank_only_1
                .solve_local(&target, &spy, &ProverConfig::default(), limits)
                .is_none()
        );
        assert_eq!(spy.0.load(Ordering::Relaxed), 0);

        // 2. With BOTH x0=1 and x0=1/3 lemmas indexed, symmetric-center ranking picks x0=1/3
        //    first and produces an independently verified L0 proof.
        let mut bank_multi = LemmaBank::default();
        bank_multi.local_index.index_verified(&p1, &c1);
        bank_multi.local_index.index_verified(&p3, &c3);
        let cert = bank_multi
            .solve_local(
                &target,
                &crate::BaselineStrategy,
                &ProverConfig::default(),
                limits,
            )
            .ok_or("expected multi-center LocalIndex proof at c = 1/3")?;
        verify_proof(&target, &cert, limits)?;
        Ok(())
    }
}
