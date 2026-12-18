//! Evolutionary Conjecture-Refutation (Pipeline 4.1) and Multi-Zero Certificate-First
//! Synthesis (Pipeline 4.2) for discovering sharp, diverse, non-trivial inequalities.
//!
//! Zero benchmark access. Every `Proved` output carries an independent L0 `ProofCert`
//! verified by `verify::verify_proof` and explicitly marks `literature_checked: false`.

use expr::{Expr, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::ToPrimitive;
use prover::BaselineStrategy;
use prover::strategy::{ProverConfig, SolveOutcome, Strategy};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use verify::{EvidenceLevel, Problem, ProofCert, verify_proof};

/// Budget for evolutionary + certificate-first inequality discovery.
#[derive(Debug, Clone)]
pub struct EvoDiscoveryBudget {
    pub seed: u64,
    pub generations: usize,
    pub population_size: usize,
    pub max_prove_attempts: usize,
    pub max_results: usize,
    pub max_per_family: usize,
    pub cert_first_samples: usize,
    pub threads: usize,
}

impl Default for EvoDiscoveryBudget {
    fn default() -> Self {
        Self {
            seed: 2026_1218,
            generations: 8,
            population_size: 80,
            max_prove_attempts: 180,
            max_results: 40,
            max_per_family: 3,
            cert_first_samples: 40,
            threads: 16,
        }
    }
}

/// Summary statistics from an evolutionary discovery run.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EvoDiscoveryStats {
    pub candidates_evaluated: usize,
    pub counterexample_filtered: usize,
    pub balanced_multi_point: usize,
    pub prove_attempts: usize,
    pub l0_proved: usize,
    pub cert_first_proved: usize,
    pub duplicates_dropped: usize,
    pub dominated_pruned: usize,
    pub family_capped: usize,
    pub distinct_families: usize,
}

/// A discovered sharp inequality with independent L0 proof certificate and interestingness score.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvoInequality {
    pub id: String,
    pub pipeline: String,
    pub family: String,
    pub variables: Vec<String>,
    pub assumptions: Vec<String>,
    pub goal: String,
    pub sharp_constant: String,
    pub equality_points: Vec<String>,
    pub ast_nodes: usize,
    pub cert_steps: usize,
    pub interestingness: f64,
    pub evidence: EvidenceLevel,
    pub literature_checked: bool,
    pub cert: ProofCert,
}

/// Simple deterministic xorshift64 PRNG (zero external RNG dependencies).
#[derive(Debug, Clone)]
struct Rng64(u64);

impl Rng64 {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range_usize(&mut self, lo: usize, hi: usize) -> usize {
        if hi <= lo {
            return lo;
        }
        lo + (self.next_u64() as usize) % (hi - lo)
    }

    fn range_i64(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi - lo) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

/// Domain / constraint kind for adversarial sampling and dominance comparison.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DomainKind {
    PosHomog3,
    PosHomog4,
    PosHomog5,
    ProdOne3,
    SumThree3,
}

/// Evolvable gene spanning 9 distinct mathematical worlds (homogeneous 3/4/5-var,
/// cubic cyclic, boundary-balanced hybrid, radical, nested radical, `abc=1`, `a+b+c=3`,
/// and asymmetric weighted inequalities).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Gene {
    /// 3-var cyclic quadratic ratio:
    /// `sum_cyc (a^2 + c0*a*b) / (d0*a^2 + d1*a*b + d2*b^2 + d3*b*c)`
    CycRat3 {
        c0: i64,
        d0: i64,
        d1: i64,
        d2: i64,
        d3: i64,
    },
    /// 3-var cyclic cubic ratio (higher-degree homogeneous):
    /// `sum_cyc a^3 / (d0*a^3 + d1*a^2*b + d2*b^3 + d3*a*b*c)`
    CycCubic3 { d0: i64, d1: i64, d2: i64, d3: i64 },
    /// 3-var hybrid boundary-balanced gene (auto-tuned for simultaneous (1,1,1) & (1,1,0) equality):
    /// `sum_cyc a^2 / (d0*a^2 + d1*b^2 + d2*b*c) + (mu_num/mu_den) * (a*b + b*c + c*a) / (a^2 + b^2 + c^2)`
    HybridBalanced3 {
        d0: i64,
        d1: i64,
        d2: i64,
        mu_num: i64,
        mu_den: i64,
    },
    /// 3-var cyclic radical ratio (IMO 2001 P2 style):
    /// `sum_cyc a / sqrt(d0*a^2 + d1*a*b + d2*b^2 + d3*b*c)`
    CycRad3 { d0: i64, d1: i64, d2: i64, d3: i64 },
    /// 3-var nested/coupled radical ratio:
    /// `sum_cyc sqrt(a^2 + k1*b*c) / (d0*a + d1*b + d2*c)`
    NestedRad3 { k1: i64, d0: i64, d1: i64, d2: i64 },
    /// 3-var constrained `a*b*c = 1` rational sum:
    /// `sum_cyc 1 / (d0 + d1*a + d2*b + d3*a*b)`
    ProdOneRat3 { d0: i64, d1: i64, d2: i64, d3: i64 },
    /// 3-var constrained `a + b + c = 3` non-homogeneous rational/radical sum:
    /// if `is_rad`: `sum_cyc a / sqrt(d0*a + d1*b + d2)` else `sum_cyc a^2 / (d0*a^2 + d1*b + d2)`
    SumFixed3 {
        is_rad: bool,
        d0: i64,
        d1: i64,
        d2: i64,
    },
    /// 3-var asymmetric weighted cyclic ratio (non-equal weights -> asymmetric minimizers):
    /// `w0*a^2/(a^2 + k0*b*c) + w1*b^2/(b^2 + k1*c*a) + w2*c^2/(c^2 + k2*a*b)`
    AsymWeighted3 {
        w0: i64,
        w1: i64,
        w2: i64,
        k0: i64,
        k1: i64,
        k2: i64,
    },
    /// 4-var cyclic quadratic ratio:
    /// `sum_cyc a^2 / (d0*a^2 + d1*b^2 + d2*c^2 + d3*b*d)`
    CycRat4 { d0: i64, d1: i64, d2: i64, d3: i64 },
    /// 5-var cyclic quadratic ratio (Shapiro-5 territory):
    /// `sum_cyc a^2 / (d0*a^2 + d1*b^2 + d2*c^2 + d3*d^2 + d4*b*e)`
    CycRat5 {
        d0: i64,
        d1: i64,
        d2: i64,
        d3: i64,
        d4: i64,
    },
}

impl Gene {
    fn domain(self) -> DomainKind {
        match self {
            Self::CycRat4 { .. } => DomainKind::PosHomog4,
            Self::CycRat5 { .. } => DomainKind::PosHomog5,
            Self::ProdOneRat3 { .. } => DomainKind::ProdOne3,
            Self::SumFixed3 { .. } => DomainKind::SumThree3,
            _ => DomainKind::PosHomog3,
        }
    }

    fn family_name(self) -> &'static str {
        match self {
            Self::CycRat3 { .. } => "cyc_rat_3v",
            Self::CycCubic3 { .. } => "cyc_cubic_3v",
            Self::HybridBalanced3 { .. } => "hybrid_balanced_3v",
            Self::CycRad3 { .. } => "cyc_rad_3v",
            Self::NestedRad3 { .. } => "nested_rad_3v",
            Self::ProdOneRat3 { .. } => "prod_one_3v",
            Self::SumFixed3 { is_rad: true, .. } => "sum_fixed_rad_3v",
            Self::SumFixed3 { is_rad: false, .. } => "sum_fixed_rat_3v",
            Self::AsymWeighted3 { .. } => "asym_weighted_3v",
            Self::CycRat4 { .. } => "cyc_rat_4v",
            Self::CycRat5 { .. } => "cyc_rat_5v",
        }
    }

    fn num_vars(self) -> usize {
        match self {
            Self::CycRat4 { .. } => 4,
            Self::CycRat5 { .. } => 5,
            _ => 3,
        }
    }

    fn has_radical(self) -> bool {
        matches!(
            self,
            Self::CycRad3 { .. } | Self::NestedRad3 { .. } | Self::SumFixed3 { is_rad: true, .. }
        )
    }

    fn is_constrained(self) -> bool {
        matches!(self, Self::ProdOneRat3 { .. } | Self::SumFixed3 { .. })
    }

    fn variables(self) -> Vec<String> {
        match self.num_vars() {
            4 => vec!["a".into(), "b".into(), "c".into(), "d".into()],
            5 => vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into()],
            _ => vec!["a".into(), "b".into(), "c".into()],
        }
    }

    fn assumptions(self) -> Vec<String> {
        let mut a: Vec<String> = self
            .variables()
            .into_iter()
            .map(|v| format!("{v} > 0"))
            .collect();
        match self.domain() {
            DomainKind::ProdOne3 => a.push("a*b*c = 1".into()),
            DomainKind::SumThree3 => a.push("a + b + c = 3".into()),
            _ => {}
        }
        a
    }

    /// Render the LHS expression string.
    fn to_expr_string(self) -> String {
        let cyc3 = [("a", "b", "c"), ("b", "c", "a"), ("c", "a", "b")];
        match self {
            Self::CycRat3 { c0, d0, d1, d2, d3 } => cyc3
                .iter()
                .map(|(x, y, z)| {
                    let num = if c0 == 0 {
                        format!("{x}^2")
                    } else {
                        format!("({x}^2 + {})", fmt_coeff_term(c0, &format!("{x}*{y}")))
                    };
                    let den = format_quad3_den(x, y, z, d0, d1, d2, d3);
                    format!("{num} / ({den})")
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::CycCubic3 { d0, d1, d2, d3 } => cyc3
                .iter()
                .map(|(x, y, z)| {
                    let mut parts = Vec::new();
                    if d0 > 0 {
                        parts.push(fmt_coeff_term(d0, &format!("{x}^3")));
                    }
                    if d1 > 0 {
                        parts.push(fmt_coeff_term(d1, &format!("{x}^2*{y}")));
                    }
                    if d2 > 0 {
                        parts.push(fmt_coeff_term(d2, &format!("{y}^3")));
                    }
                    if d3 > 0 {
                        parts.push(fmt_coeff_term(d3, &format!("{x}*{y}*{z}")));
                    }
                    format!("{x}^3 / ({})", parts.join(" + "))
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::HybridBalanced3 {
                d0,
                d1,
                d2,
                mu_num,
                mu_den,
            } => {
                let base = cyc3
                    .iter()
                    .map(|(x, y, z)| {
                        let den = format_quad3_den(x, y, z, d0, 0, d1, d2);
                        format!("{x}^2 / ({den})")
                    })
                    .collect::<Vec<_>>()
                    .join(" + ");
                if mu_num == 0 {
                    base
                } else if mu_den == 1 {
                    if mu_num > 0 {
                        format!("{base} + {mu_num}*(a*b + b*c + c*a) / (a^2 + b^2 + c^2)")
                    } else {
                        let abs_m = -mu_num;
                        format!("{base} - {abs_m}*(a*b + b*c + c*a) / (a^2 + b^2 + c^2)")
                    }
                } else if mu_num > 0 {
                    format!("{base} + ({mu_num}/{mu_den})*(a*b + b*c + c*a) / (a^2 + b^2 + c^2)")
                } else {
                    let abs_m = -mu_num;
                    format!("{base} - ({abs_m}/{mu_den})*(a*b + b*c + c*a) / (a^2 + b^2 + c^2)")
                }
            }
            Self::CycRad3 { d0, d1, d2, d3 } => cyc3
                .iter()
                .map(|(x, y, z)| {
                    let den = format_quad3_den(x, y, z, d0, d1, d2, d3);
                    format!("{x} / sqrt({den})")
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::NestedRad3 { k1, d0, d1, d2 } => cyc3
                .iter()
                .map(|(x, y, z)| {
                    let mut dparts = Vec::new();
                    if d0 > 0 {
                        dparts.push(fmt_coeff_term(d0, x));
                    }
                    if d1 > 0 {
                        dparts.push(fmt_coeff_term(d1, y));
                    }
                    if d2 > 0 {
                        dparts.push(fmt_coeff_term(d2, z));
                    }
                    format!(
                        "sqrt({x}^2 + {}) / ({})",
                        fmt_coeff_term(k1, &format!("{y}*{z}")),
                        dparts.join(" + ")
                    )
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::ProdOneRat3 { d0, d1, d2, d3 } => cyc3
                .iter()
                .map(|(x, y, _)| {
                    let mut parts = Vec::new();
                    if d0 > 0 {
                        parts.push(d0.to_string());
                    }
                    if d1 > 0 {
                        parts.push(fmt_coeff_term(d1, x));
                    }
                    if d2 > 0 {
                        parts.push(fmt_coeff_term(d2, y));
                    }
                    if d3 > 0 {
                        parts.push(fmt_coeff_term(d3, &format!("{x}*{y}")));
                    }
                    format!("1 / ({})", parts.join(" + "))
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::SumFixed3 { is_rad, d0, d1, d2 } => cyc3
                .iter()
                .map(|(x, y, _)| {
                    let mut parts = Vec::new();
                    if is_rad {
                        if d0 > 0 {
                            parts.push(fmt_coeff_term(d0, x));
                        }
                        if d1 > 0 {
                            parts.push(fmt_coeff_term(d1, y));
                        }
                        if d2 > 0 {
                            parts.push(d2.to_string());
                        }
                        format!("{x} / sqrt({})", parts.join(" + "))
                    } else {
                        if d0 > 0 {
                            parts.push(fmt_coeff_term(d0, &format!("{x}^2")));
                        }
                        if d1 > 0 {
                            parts.push(fmt_coeff_term(d1, y));
                        }
                        if d2 > 0 {
                            parts.push(d2.to_string());
                        }
                        format!("{x}^2 / ({})", parts.join(" + "))
                    }
                })
                .collect::<Vec<_>>()
                .join(" + "),
            Self::AsymWeighted3 {
                w0,
                w1,
                w2,
                k0,
                k1,
                k2,
            } => {
                let items = [
                    ("a", "b", "c", w0, k0),
                    ("b", "c", "a", w1, k1),
                    ("c", "a", "b", w2, k2),
                ];
                items
                    .iter()
                    .map(|(x, y, z, w, k)| {
                        format!(
                            "{} / ({x}^2 + {})",
                            fmt_coeff_term(*w, &format!("{x}^2")),
                            fmt_coeff_term(*k, &format!("{y}*{z}"))
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" + ")
            }
            Self::CycRat4 { d0, d1, d2, d3 } => {
                let cyc = [
                    ("a", "b", "c", "d"),
                    ("b", "c", "d", "a"),
                    ("c", "d", "a", "b"),
                    ("d", "a", "b", "c"),
                ];
                cyc.iter()
                    .map(|(x, y, z, w)| {
                        let mut parts = Vec::new();
                        if d0 > 0 {
                            parts.push(fmt_coeff_term(d0, &format!("{x}^2")));
                        }
                        if d1 > 0 {
                            parts.push(fmt_coeff_term(d1, &format!("{y}^2")));
                        }
                        if d2 > 0 {
                            parts.push(fmt_coeff_term(d2, &format!("{z}^2")));
                        }
                        if d3 > 0 {
                            parts.push(fmt_coeff_term(d3, &format!("{y}*{w}")));
                        }
                        format!("{x}^2 / ({})", parts.join(" + "))
                    })
                    .collect::<Vec<_>>()
                    .join(" + ")
            }
            Self::CycRat5 { d0, d1, d2, d3, d4 } => {
                let cyc = [
                    ("a", "b", "c", "d", "e"),
                    ("b", "c", "d", "e", "a"),
                    ("c", "d", "e", "a", "b"),
                    ("d", "e", "a", "b", "c"),
                    ("e", "a", "b", "c", "d"),
                ];
                cyc.iter()
                    .map(|(x, y, z, w, t)| {
                        let mut parts = Vec::new();
                        if d0 > 0 {
                            parts.push(fmt_coeff_term(d0, &format!("{x}^2")));
                        }
                        if d1 > 0 {
                            parts.push(fmt_coeff_term(d1, &format!("{y}^2")));
                        }
                        if d2 > 0 {
                            parts.push(fmt_coeff_term(d2, &format!("{z}^2")));
                        }
                        if d3 > 0 {
                            parts.push(fmt_coeff_term(d3, &format!("{w}^2")));
                        }
                        if d4 > 0 {
                            parts.push(fmt_coeff_term(d4, &format!("{y}*{t}")));
                        }
                        format!("{x}^2 / ({})", parts.join(" + "))
                    })
                    .collect::<Vec<_>>()
                    .join(" + ")
            }
        }
    }

    /// Fast f64 evaluation on a valid domain point `x`.
    fn eval_f64(self, x: &[f64]) -> Option<f64> {
        match self {
            Self::CycRat3 { c0, d0, d1, d2, d3 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
                    let num = u * u + (c0 as f64) * u * v;
                    let den = (d0 as f64) * u * u
                        + (d1 as f64) * u * v
                        + (d2 as f64) * v * v
                        + (d3 as f64) * v * w;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += num / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::CycCubic3 { d0, d1, d2, d3 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
                    let den = (d0 as f64) * u * u * u
                        + (d1 as f64) * u * u * v
                        + (d2 as f64) * v * v * v
                        + (d3 as f64) * u * v * w;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += (u * u * u) / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::HybridBalanced3 {
                d0,
                d1,
                d2,
                mu_num,
                mu_den,
            } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
                    let den = (d0 as f64) * u * u + (d1 as f64) * v * v + (d2 as f64) * v * w;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += (u * u) / den;
                }
                let q = a * a + b * b + c * c;
                if q <= 1e-18 {
                    return None;
                }
                let mu = (mu_num as f64) / (mu_den as f64);
                let val = sum + mu * (a * b + b * c + c * a) / q;
                val.is_finite().then_some(val)
            }
            Self::CycRad3 { d0, d1, d2, d3 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
                    let den = (d0 as f64) * u * u
                        + (d1 as f64) * u * v
                        + (d2 as f64) * v * v
                        + (d3 as f64) * v * w;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += u / den.sqrt();
                }
                sum.is_finite().then_some(sum)
            }
            Self::NestedRad3 { k1, d0, d1, d2 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
                    let rad = u * u + (k1 as f64) * v * w;
                    let den = (d0 as f64) * u + (d1 as f64) * v + (d2 as f64) * w;
                    if rad < 0.0 || den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += rad.sqrt() / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::ProdOneRat3 { d0, d1, d2, d3 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v) in [(a, b), (b, c), (c, a)] {
                    let den = (d0 as f64) + (d1 as f64) * u + (d2 as f64) * v + (d3 as f64) * u * v;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += 1.0 / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::SumFixed3 { is_rad, d0, d1, d2 } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let mut sum = 0.0;
                for (u, v) in [(a, b), (b, c), (c, a)] {
                    if is_rad {
                        let den = (d0 as f64) * u + (d1 as f64) * v + (d2 as f64);
                        if den <= 1e-18 || !den.is_finite() {
                            return None;
                        }
                        sum += u / den.sqrt();
                    } else {
                        let den = (d0 as f64) * u * u + (d1 as f64) * v + (d2 as f64);
                        if den <= 1e-18 || !den.is_finite() {
                            return None;
                        }
                        sum += (u * u) / den;
                    }
                }
                sum.is_finite().then_some(sum)
            }
            Self::AsymWeighted3 {
                w0,
                w1,
                w2,
                k0,
                k1,
                k2,
            } => {
                let (a, b, c) = (x[0], x[1], x[2]);
                let items = [(a, b, c, w0, k0), (b, c, a, w1, k1), (c, a, b, w2, k2)];
                let mut sum = 0.0;
                for (u, v, w, wt, k) in items {
                    let den = u * u + (k as f64) * v * w;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += (wt as f64) * u * u / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::CycRat4 { d0, d1, d2, d3 } => {
                let (a, b, c, d) = (x[0], x[1], x[2], x[3]);
                let mut sum = 0.0;
                for (u, v, w, t) in [(a, b, c, d), (b, c, d, a), (c, d, a, b), (d, a, b, c)] {
                    let den = (d0 as f64) * u * u
                        + (d1 as f64) * v * v
                        + (d2 as f64) * w * w
                        + (d3 as f64) * v * t;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += (u * u) / den;
                }
                sum.is_finite().then_some(sum)
            }
            Self::CycRat5 { d0, d1, d2, d3, d4 } => {
                let (a, b, c, d, e) = (x[0], x[1], x[2], x[3], x[4]);
                let mut sum = 0.0;
                for (u, v, w, p, q) in [
                    (a, b, c, d, e),
                    (b, c, d, e, a),
                    (c, d, e, a, b),
                    (d, e, a, b, c),
                    (e, a, b, c, d),
                ] {
                    let den = (d0 as f64) * u * u
                        + (d1 as f64) * v * v
                        + (d2 as f64) * w * w
                        + (d3 as f64) * p * p
                        + (d4 as f64) * v * q;
                    if den <= 1e-18 || !den.is_finite() {
                        return None;
                    }
                    sum += (u * u) / den;
                }
                sum.is_finite().then_some(sum)
            }
        }
    }

    fn random(rng: &mut Rng64) -> Self {
        match rng.range_usize(0, 10) {
            0 => {
                let c0 = rng.range_i64(0, 3);
                let d0 = rng.range_i64(1, 5);
                let d1 = rng.range_i64(0, 5);
                let d2 = rng.range_i64(0, 5);
                let d3 = rng.range_i64(0, 6);
                let (d1, d2, d3) = if d1 + d2 + d3 == 0 {
                    (1, 1, 0)
                } else {
                    (d1, d2, d3)
                };
                Self::CycRat3 { c0, d0, d1, d2, d3 }
            }
            1 => {
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(0, 4);
                let d2 = rng.range_i64(1, 4);
                let d3 = rng.range_i64(0, 5);
                Self::CycCubic3 { d0, d1, d2, d3 }
            }
            2 => {
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(0, 4);
                let d2 = rng.range_i64(1, 6);
                let mut g = Self::HybridBalanced3 {
                    d0,
                    d1,
                    d2,
                    mu_num: 0,
                    mu_den: 1,
                };
                g.tune_boundary_balance();
                g
            }
            3 => {
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(0, 4);
                let d2 = rng.range_i64(0, 4);
                let d3 = rng.range_i64(1, 9);
                Self::CycRad3 { d0, d1, d2, d3 }
            }
            4 => {
                let k1 = rng.range_i64(1, 9);
                let d0 = rng.range_i64(0, 3);
                let d1 = rng.range_i64(1, 4);
                let d2 = rng.range_i64(1, 4);
                Self::NestedRad3 { k1, d0, d1, d2 }
            }
            5 => {
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(1, 4);
                let d2 = rng.range_i64(0, 3);
                let d3 = rng.range_i64(0, 4);
                Self::ProdOneRat3 { d0, d1, d2, d3 }
            }
            6 => {
                let is_rad = rng.range_usize(0, 2) == 0;
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(0, 4);
                let d2 = rng.range_i64(1, 5);
                Self::SumFixed3 { is_rad, d0, d1, d2 }
            }
            7 => {
                let w0 = rng.range_i64(1, 4);
                let w1 = rng.range_i64(1, 4);
                let w2 = rng.range_i64(1, 4);
                let (w0, w1, w2) = if w0 == w1 && w1 == w2 {
                    (w0, w1 + 1, w2)
                } else {
                    (w0, w1, w2)
                };
                let k0 = rng.range_i64(1, 5);
                let k1 = rng.range_i64(1, 5);
                let k2 = rng.range_i64(1, 5);
                Self::AsymWeighted3 {
                    w0,
                    w1,
                    w2,
                    k0,
                    k1,
                    k2,
                }
            }
            8 => {
                let d0 = rng.range_i64(1, 4);
                let d1 = rng.range_i64(0, 4);
                let d2 = rng.range_i64(1, 4);
                let d3 = rng.range_i64(0, 5);
                Self::CycRat4 { d0, d1, d2, d3 }
            }
            _ => {
                let d0 = rng.range_i64(1, 3);
                let d1 = rng.range_i64(1, 3);
                let d2 = rng.range_i64(0, 3);
                let d3 = rng.range_i64(0, 3);
                let d4 = rng.range_i64(0, 4);
                Self::CycRat5 { d0, d1, d2, d3, d4 }
            }
        }
    }

    /// Automatic multi-point equality tuning (Cutting-Plane):
    /// For `HybridBalanced3`, solves for the exact rational `mu = mu_num / mu_den`
    /// that makes `F(1,1,1) == F(1,1,0)` simultaneously!
    fn tune_boundary_balance(&mut self) -> bool {
        if let Self::HybridBalanced3 { d0, d1, d2, .. } = *self {
            if d0 <= 0 || d0 + d1 <= 0 || d0 + d1 + d2 <= 0 {
                return false;
            }
            let base_111 = BigRational::new(BigInt::from(3), BigInt::from(d0 + d1 + d2));
            let base_110 = BigRational::new(BigInt::from(1), BigInt::from(d0 + d1))
                + BigRational::new(BigInt::from(1), BigInt::from(d0));
            let mu = BigRational::from_integer(BigInt::from(2)) * (base_110 - base_111);
            if let (Some(n), Some(d)) = (mu.numer().to_i64(), mu.denom().to_i64())
                && n != 0
                && n.abs() <= 120
                && d <= 120
            {
                *self = Self::HybridBalanced3 {
                    d0,
                    d1,
                    d2,
                    mu_num: n,
                    mu_den: d,
                };
                return true;
            }
        }
        false
    }

    fn mutate(self, rng: &mut Rng64) -> Self {
        let delta = if rng.range_usize(0, 2) == 0 { 1 } else { -1 };
        match self {
            Self::CycRat3 { c0, d0, d1, d2, d3 } => {
                let mut v = [c0, d0, d1, d2, d3];
                let idx = rng.range_usize(0, 5);
                v[idx] = (v[idx] + delta).clamp(if idx == 1 { 1 } else { 0 }, 8);
                if v[2] + v[3] + v[4] == 0 {
                    v[4] = 1;
                }
                Self::CycRat3 {
                    c0: v[0],
                    d0: v[1],
                    d1: v[2],
                    d2: v[3],
                    d3: v[4],
                }
            }
            Self::CycCubic3 { d0, d1, d2, d3 } => {
                let mut v = [d0, d1, d2, d3];
                let idx = rng.range_usize(0, 4);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 6);
                if v[1] + v[2] + v[3] == 0 {
                    v[2] = 1;
                }
                Self::CycCubic3 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    d3: v[3],
                }
            }
            Self::HybridBalanced3 { d0, d1, d2, .. } => {
                let mut v = [d0, d1, d2];
                let idx = rng.range_usize(0, 3);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 8);
                if v[1] + v[2] == 0 {
                    v[2] = 1;
                }
                let mut g = Self::HybridBalanced3 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    mu_num: 0,
                    mu_den: 1,
                };
                g.tune_boundary_balance();
                g
            }
            Self::CycRad3 { d0, d1, d2, d3 } => {
                let mut v = [d0, d1, d2, d3];
                let idx = rng.range_usize(0, 4);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 12);
                if v[1] + v[2] + v[3] == 0 {
                    v[3] = 1;
                }
                Self::CycRad3 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    d3: v[3],
                }
            }
            Self::NestedRad3 { k1, d0, d1, d2 } => {
                let mut v = [k1, d0, d1, d2];
                let idx = rng.range_usize(0, 4);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 10);
                if v[1] + v[2] + v[3] == 0 {
                    v[2] = 1;
                }
                Self::NestedRad3 {
                    k1: v[0],
                    d0: v[1],
                    d1: v[2],
                    d2: v[3],
                }
            }
            Self::ProdOneRat3 { d0, d1, d2, d3 } => {
                let mut v = [d0, d1, d2, d3];
                let idx = rng.range_usize(0, 4);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 6);
                if v[1] + v[2] + v[3] == 0 {
                    v[1] = 1;
                }
                Self::ProdOneRat3 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    d3: v[3],
                }
            }
            Self::SumFixed3 { is_rad, d0, d1, d2 } => {
                let mut v = [d0, d1, d2];
                let idx = rng.range_usize(0, 3);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 || idx == 2 { 1 } else { 0 }, 6);
                Self::SumFixed3 {
                    is_rad,
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                }
            }
            Self::AsymWeighted3 {
                w0,
                w1,
                w2,
                k0,
                k1,
                k2,
            } => {
                let mut v = [w0, w1, w2, k0, k1, k2];
                let idx = rng.range_usize(0, 6);
                v[idx] = (v[idx] + delta).clamp(1, 6);
                Self::AsymWeighted3 {
                    w0: v[0],
                    w1: v[1],
                    w2: v[2],
                    k0: v[3],
                    k1: v[4],
                    k2: v[5],
                }
            }
            Self::CycRat4 { d0, d1, d2, d3 } => {
                let mut v = [d0, d1, d2, d3];
                let idx = rng.range_usize(0, 4);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 6);
                if v[1] + v[2] + v[3] == 0 {
                    v[1] = 1;
                }
                Self::CycRat4 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    d3: v[3],
                }
            }
            Self::CycRat5 { d0, d1, d2, d3, d4 } => {
                let mut v = [d0, d1, d2, d3, d4];
                let idx = rng.range_usize(0, 5);
                v[idx] = (v[idx] + delta).clamp(if idx == 0 { 1 } else { 0 }, 4);
                if v[1] + v[2] + v[3] + v[4] == 0 {
                    v[1] = 1;
                }
                Self::CycRat5 {
                    d0: v[0],
                    d1: v[1],
                    d2: v[2],
                    d3: v[3],
                    d4: v[4],
                }
            }
        }
    }

    fn crossover(self, other: Self, rng: &mut Rng64) -> Self {
        match (self, other) {
            (
                Self::CycRat3 { c0, d0, d1, d2, d3 },
                Self::CycRat3 {
                    c0: oc0,
                    d0: od0,
                    d1: od1,
                    d2: od2,
                    d3: od3,
                },
            ) => Self::CycRat3 {
                c0: if rng.range_usize(0, 2) == 0 { c0 } else { oc0 },
                d0: if rng.range_usize(0, 2) == 0 { d0 } else { od0 },
                d1: if rng.range_usize(0, 2) == 0 { d1 } else { od1 },
                d2: if rng.range_usize(0, 2) == 0 { d2 } else { od2 },
                d3: if rng.range_usize(0, 2) == 0 { d3 } else { od3 },
            },
            (
                Self::CycRad3 { d0, d1, d2, d3 },
                Self::CycRad3 {
                    d0: od0,
                    d1: od1,
                    d2: od2,
                    d3: od3,
                },
            ) => Self::CycRad3 {
                d0: if rng.range_usize(0, 2) == 0 { d0 } else { od0 },
                d1: if rng.range_usize(0, 2) == 0 { d1 } else { od1 },
                d2: if rng.range_usize(0, 2) == 0 { d2 } else { od2 },
                d3: if rng.range_usize(0, 2) == 0 { d3 } else { od3 },
            },
            (
                Self::CycRat4 { d0, d1, d2, d3 },
                Self::CycRat4 {
                    d0: od0,
                    d1: od1,
                    d2: od2,
                    d3: od3,
                },
            ) => Self::CycRat4 {
                d0: if rng.range_usize(0, 2) == 0 { d0 } else { od0 },
                d1: if rng.range_usize(0, 2) == 0 { d1 } else { od1 },
                d2: if rng.range_usize(0, 2) == 0 { d2 } else { od2 },
                d3: if rng.range_usize(0, 2) == 0 { d3 } else { od3 },
            },
            _ => self.mutate(rng),
        }
    }
}

fn fmt_coeff_term(c: i64, term: &str) -> String {
    if c == 1 {
        term.to_string()
    } else {
        format!("{c}*{term}")
    }
}

fn format_quad3_den(x: &str, y: &str, z: &str, d0: i64, d1: i64, d2: i64, d3: i64) -> String {
    let mut parts = Vec::new();
    if d0 > 0 {
        parts.push(fmt_coeff_term(d0, &format!("{x}^2")));
    }
    if d1 > 0 {
        parts.push(fmt_coeff_term(d1, &format!("{x}*{y}")));
    }
    if d2 > 0 {
        parts.push(fmt_coeff_term(d2, &format!("{y}^2")));
    }
    if d3 > 0 {
        parts.push(fmt_coeff_term(d3, &format!("{y}*{z}")));
    }
    parts.join(" + ")
}

/// Project a raw positive point onto the domain's constraint manifold.
fn project_to_domain(pt: &[f64], domain: DomainKind) -> Vec<f64> {
    match domain {
        DomainKind::ProdOne3 => {
            // Clamp a, b to [1e-3, 1e3] so c = 1/(a*b) stays strictly in [1e-6, 1e6]
            // and preserves a*b*c == 1.0 without distortion.
            let a = pt[0].clamp(1e-3, 1e3);
            let b = pt[1].clamp(1e-3, 1e3);
            let c = 1.0 / (a * b);
            vec![a, b, c]
        }
        DomainKind::SumThree3 => {
            let s: f64 = pt.iter().map(|v| v.max(1e-7)).sum();
            if s <= 1e-12 {
                vec![1.0, 1.0, 1.0]
            } else {
                pt.iter().map(|v| 3.0 * v.max(1e-7) / s).collect()
            }
        }
        _ => pt.iter().map(|v| v.clamp(1e-7, 1e5)).collect(),
    }
}

fn default_pool_for_domain(domain: DomainKind) -> Vec<Vec<f64>> {
    let eps = 1e-6;
    match domain {
        DomainKind::PosHomog3 => vec![
            vec![1.0, 1.0, 1.0],
            vec![1.0, 1.0, eps],
            vec![1.0, eps, 1.0],
            vec![eps, 1.0, 1.0],
            vec![1.0, eps, eps],
            vec![eps, 1.0, eps],
            vec![eps, eps, 1.0],
            vec![2.0, 1.0, eps],
            vec![1.0, 2.0, eps],
            vec![2.0, 1.0, 1.0],
            vec![1.0, 2.0, 1.0],
            vec![1.0, 1.0, 2.0],
            vec![3.0, 2.0, 1.0],
            vec![1.0, 2.0, 3.0],
            vec![4.0, 1.0, 1.0],
            vec![1.0, 4.0, 2.0],
            vec![5.0, 2.0, 1.0],
            vec![1.0, 5.0, 2.0],
            vec![10.0, 1.0, 0.2],
            vec![0.2, 1.0, 10.0],
            vec![1.0, 1.5, 2.25],
        ],
        DomainKind::PosHomog4 => vec![
            vec![1.0, 1.0, 1.0, 1.0],
            vec![1.0, 1.0, 1.0, eps],
            vec![1.0, 1.0, eps, eps],
            vec![1.0, eps, 1.0, eps],
            vec![1.0, eps, eps, eps],
            vec![2.0, 1.0, 1.0, 1.0],
            vec![2.0, 1.0, 2.0, 1.0],
            vec![3.0, 2.0, 1.0, eps],
            vec![1.0, 2.0, 3.0, 4.0],
            vec![4.0, 1.0, 2.0, 1.0],
            vec![5.0, 1.0, 5.0, 1.0],
            vec![1.0, 4.0, 1.0, 0.2],
        ],
        DomainKind::PosHomog5 => vec![
            vec![1.0, 1.0, 1.0, 1.0, 1.0],
            vec![1.0, 1.0, 1.0, 1.0, eps],
            vec![1.0, 1.0, 1.0, eps, eps],
            vec![1.0, eps, 1.0, eps, 1.0],
            vec![1.0, eps, eps, eps, eps],
            vec![2.0, 1.0, 2.0, 1.0, 1.0],
            vec![3.0, 1.0, 3.0, 1.0, eps],
            vec![1.0, 2.0, 3.0, 4.0, 5.0],
            vec![5.0, 1.0, 2.0, 1.0, 3.0],
        ],
        DomainKind::ProdOne3 => vec![
            vec![1.0, 1.0, 1.0],
            vec![2.0, 0.5, 1.0],
            vec![4.0, 0.5, 0.5],
            vec![0.5, 0.5, 4.0],
            vec![10.0, 0.1, 1.0],
            vec![100.0, 0.01, 1.0],
            vec![100.0, 100.0, 1e-4],
            vec![1e-3, 1e-3, 1e6],
            vec![2.0, 3.0, 1.0 / 6.0],
            vec![3.0, 0.25, 4.0 / 3.0],
            vec![0.1, 5.0, 2.0],
            vec![10.0, 0.2, 0.5],
        ],
        DomainKind::SumThree3 => vec![
            vec![1.0, 1.0, 1.0],
            vec![1.5, 1.5, eps],
            vec![1.5, eps, 1.5],
            vec![3.0 - 2.0 * eps, eps, eps],
            vec![2.0, 1.0, eps],
            vec![1.0, 2.0, eps],
            vec![2.0, 0.5, 0.5],
            vec![0.5, 2.0, 0.5],
            vec![2.5, 0.25, 0.25],
            vec![1.5, 1.0, 0.5],
            vec![0.5, 1.0, 1.5],
            vec![2.8, 0.15, 0.05],
        ],
    }
}

/// Multi-start constraint-preserving pattern search to find empirical global infimum.
fn refine_infimum(gene: Gene, pool: &[Vec<f64>]) -> Option<(f64, Vec<f64>)> {
    let domain = gene.domain();
    let mut best_val = f64::INFINITY;
    let mut best_pt: Option<Vec<f64>> = None;
    for pt in pool {
        if let Some(v) = gene.eval_f64(pt)
            && v < best_val
        {
            best_val = v;
            best_pt = Some(pt.clone());
        }
    }
    let mut cur = best_pt?;
    let n = cur.len();
    let mut step = 0.5_f64;
    for _ in 0..18 {
        let mut improved = false;
        let active_dims = if domain == DomainKind::ProdOne3 { 2 } else { n };
        for i in 0..active_dims {
            let backup = cur.clone();
            for factor in [1.0 + step, 1.0 / (1.0 + step)] {
                let mut trial = backup.clone();
                trial[i] *= factor;
                trial = project_to_domain(&trial, domain);
                if let Some(v) = gene.eval_f64(&trial)
                    && v + 1e-12 < best_val
                {
                    best_val = v;
                    cur = trial;
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            step *= 0.5;
            if step < 1e-5 {
                break;
            }
        }
    }
    Some((best_val, cur))
}

/// Snap a float infimum to a clean exact rational or `p/q * sqrt(d)` expression string.
/// Priority: small-denominator rationals (den <= 12) -> clean quadratic radicals -> medium rationals
/// with strict 1e-6 tolerance so irrational minima never snap to loose approximations like 35/33.
fn snap_exact_constant(val: f64, allow_radical: bool) -> Option<String> {
    if !val.is_finite() || val <= 1e-6 {
        return None;
    }
    let find_best_rat = |max_den: i64, tol: f64| -> Option<String> {
        let mut best: Option<(i64, i64, f64)> = None;
        for den in 1..=max_den {
            let num = (val * den as f64).round() as i64;
            if num <= 0 {
                continue;
            }
            let err = (val - (num as f64) / (den as f64)).abs();
            if err < tol {
                let replace = match best {
                    None => true,
                    Some((_, _, be)) => err < be - 1e-9,
                };
                if replace {
                    best = Some((num, den, err));
                }
            }
        }
        best.map(|(num, den, _)| {
            let r = BigRational::new(BigInt::from(num), BigInt::from(den));
            if r.denom() == &BigInt::from(1) {
                r.numer().to_string()
            } else {
                format!("{}/{}", r.numer(), r.denom())
            }
        })
    };

    // 1. Small-denominator rational first
    if let Some(s) = find_best_rat(12, 1e-5) {
        return Some(s);
    }
    // 2. Clean quadratic radical `(p/q)*sqrt(d)` before high-denominator rationals
    if allow_radical {
        let mut best_rad: Option<(i64, i64, i64, f64)> = None;
        for d in [2_i64, 3, 5, 6, 7, 10, 11, 13, 14, 15] {
            let scaled = val / (d as f64).sqrt();
            for den in 1..=8_i64 {
                let num = (scaled * den as f64).round() as i64;
                if num <= 0 {
                    continue;
                }
                let approx = (num as f64 / den as f64) * (d as f64).sqrt();
                let err = (val - approx).abs();
                if err < 1e-5 {
                    let replace = match best_rad {
                        None => true,
                        Some((_, _, _, be)) => err < be - 1e-9,
                    };
                    if replace {
                        best_rad = Some((num, den, d, err));
                    }
                }
            }
        }
        if let Some((num, den, d, _)) = best_rad {
            let r = BigRational::new(BigInt::from(num), BigInt::from(den));
            let n_str = r.numer().to_string();
            let d_str = r.denom().to_string();
            return Some(
                if r.numer() == &BigInt::from(1) && r.denom() == &BigInt::from(1) {
                    format!("sqrt({d})")
                } else if r.denom() == &BigInt::from(1) {
                    format!("{n_str}*sqrt({d})")
                } else if r.numer() == &BigInt::from(1) {
                    format!("sqrt({d})/{d_str}")
                } else {
                    format!("({n_str}/{d_str})*sqrt({d})")
                },
            );
        }
    }
    // 3. Medium-denominator rational only if ultra-tight (1e-6)
    find_best_rat(36, 1e-6)
}

fn count_expr_nodes(e: &Expr) -> usize {
    match e {
        Expr::Num(_) | Expr::Var(_) => 1,
        Expr::Neg(a) => 1 + count_expr_nodes(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            1 + count_expr_nodes(a) + count_expr_nodes(b)
        }
        Expr::Pow(a, _) => 1 + count_expr_nodes(a),
        Expr::Call(_, args) => 1 + args.iter().map(count_expr_nodes).sum::<usize>(),
    }
}

fn count_rel_nodes(r: &Relation) -> usize {
    1 + count_expr_nodes(&r.lhs) + count_expr_nodes(&r.rhs)
}

/// Recursively count total L0 proof steps across top-level steps and case-split branches.
fn count_cert_steps(cert: &ProofCert) -> usize {
    let split_steps = cert.case_split.as_ref().map_or(0, |cs| {
        count_cert_steps(&cs.nonneg_branch) + count_cert_steps(&cs.nonpos_branch)
    });
    cert.steps.len() + split_steps
}

/// Dynamically detect verified canonical equality points for any parsed `Expr >= rhs_val`.
/// Uses `eps = 1e-12` for boundary limits and strict `1e-5` tolerance so infinite/loose points
/// are never falsely tagged as equality points.
fn detect_expr_equality_points(
    lhs: &Expr,
    rhs_val: f64,
    vars: &[String],
    domain: DomainKind,
    asymmetric: bool,
    minimizer: Option<&[f64]>,
) -> Vec<String> {
    let mut pts = Vec::new();
    let tol = 1e-5;
    let eps = 1e-12;
    let eval_at = |coords: &[f64]| -> Option<f64> {
        let env: BTreeMap<String, f64> = vars.iter().cloned().zip(coords.iter().copied()).collect();
        let v = lhs.eval_f64(&env)?;
        v.is_finite().then_some(v)
    };

    let probes: Vec<(&str, Vec<f64>)> = match domain {
        DomainKind::PosHomog3 => {
            if asymmetric {
                vec![
                    ("(1,1,1)", vec![1.0, 1.0, 1.0]),
                    ("(1,1,0)", vec![1.0, 1.0, eps]),
                    ("(1,0,1)", vec![1.0, eps, 1.0]),
                    ("(0,1,1)", vec![eps, 1.0, 1.0]),
                    ("(1,0,0)", vec![1.0, eps, eps]),
                    ("(0,1,0)", vec![eps, 1.0, eps]),
                    ("(0,0,1)", vec![eps, eps, 1.0]),
                ]
            } else {
                vec![
                    ("(1,1,1)", vec![1.0, 1.0, 1.0]),
                    ("(1,1,0)", vec![1.0, 1.0, eps]),
                    ("(1,0,0)", vec![1.0, eps, eps]),
                    ("(2,1,0)", vec![2.0, 1.0, eps]),
                ]
            }
        }
        DomainKind::PosHomog4 => vec![
            ("(1,1,1,1)", vec![1.0, 1.0, 1.0, 1.0]),
            ("(1,1,1,0)", vec![1.0, 1.0, 1.0, eps]),
            ("(1,1,0,0)", vec![1.0, 1.0, eps, eps]),
            ("(1,0,1,0)", vec![1.0, eps, 1.0, eps]),
            ("(1,0,0,0)", vec![1.0, eps, eps, eps]),
        ],
        DomainKind::PosHomog5 => vec![
            ("(1,1,1,1,1)", vec![1.0, 1.0, 1.0, 1.0, 1.0]),
            ("(1,1,1,1,0)", vec![1.0, 1.0, 1.0, 1.0, eps]),
            ("(1,0,1,0,1)", vec![1.0, eps, 1.0, eps, 1.0]),
            ("(1,0,0,0,0)", vec![1.0, eps, eps, eps, eps]),
        ],
        DomainKind::ProdOne3 => vec![
            ("(1,1,1)", vec![1.0, 1.0, 1.0]),
            ("(inf,0,1)", vec![1e6, 1e-6, 1.0]),
            ("(inf,inf,0)", vec![1e4, 1e4, 1e-8]),
        ],
        DomainKind::SumThree3 => vec![
            ("(1,1,1)", vec![1.0, 1.0, 1.0]),
            ("(3/2,3/2,0)", vec![1.5, 1.5, eps]),
            ("(3,0,0)", vec![3.0 - 2.0 * eps, eps, eps]),
        ],
    };

    for (label, p) in probes {
        if let Some(v) = eval_at(&p)
            && (v - rhs_val).abs() < tol
        {
            pts.push(label.to_string());
        }
    }

    if pts.is_empty()
        && let Some(m) = minimizer
        && m.iter().all(|&v| v > 1e-3 && v < 1e3)
        && let Some(v) = eval_at(m)
        && (v - rhs_val).abs() < tol
    {
        let min_v = m.iter().copied().fold(f64::INFINITY, f64::min);
        let max_v = m.iter().copied().fold(0.0_f64, f64::max);
        if max_v > 1.05 * min_v {
            pts.push("asymmetric_interior".to_string());
        }
    }
    pts
}

/// Fast gene-level wrapper for screening before AST parsing.
fn detect_equality_points(gene: Gene, c_val: f64, minimizer: &[f64]) -> Vec<String> {
    let Ok(lhs) = parse(&gene.to_expr_string()) else {
        return Vec::new();
    };
    detect_expr_equality_points(
        &lhs,
        c_val,
        &gene.variables(),
        gene.domain(),
        matches!(gene, Gene::AsymWeighted3 { .. }),
        Some(minimizer),
    )
}

fn compute_interestingness(
    ast_nodes: usize,
    cert_steps: usize,
    equality_points: usize,
    has_radical: bool,
    is_constrained: bool,
    num_vars: usize,
) -> f64 {
    let depth_term = 10.0 * (1.0 + cert_steps as f64).ln();
    let sharp_term = 14.0 * (equality_points as f64);
    let radical_bonus = if has_radical { 8.0 } else { 0.0 };
    let constraint_bonus = if is_constrained { 7.0 } else { 0.0 };
    let dim_bonus = match num_vars {
        4 => 10.0,
        5.. => 18.0,
        _ => 0.0,
    };
    let simplicity_denom = 1.0 + 0.025 * (ast_nodes as f64);
    let raw =
        (depth_term + sharp_term + radical_bonus + constraint_bonus + dim_bonus) / simplicity_denom;
    (raw * 100.0).round() / 100.0
}

#[derive(Debug, Clone)]
struct ScreenedCandidate {
    gene: Gene,
    sharp_const: String,
    c_f64: f64,
    equality_points: Vec<String>,
    pre_score: f64,
}

struct CertFirstTemplate {
    id: String,
    family: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
    sharp_const: String,
}

/// Pipeline 4.2: Diverse Multi-Zero SOS Certificate-First Synthesis.
/// Generates structurally distinct multi-zero polynomial/rational families (instead of
/// redundant convex combinations of a single generator), and verifies independently with L0.
fn run_certificate_first_synthesis(
    budget: &EvoDiscoveryBudget,
    cfg: &ProverConfig,
) -> Vec<EvoInequality> {
    let mut templates: Vec<CertFirstTemplate> = Vec::new();
    let mut rng = Rng64::new(budget.seed ^ 0x517c_c1b7_2722_0a95);

    for _ in 0..budget.cert_first_samples {
        match rng.range_usize(0, 5) {
            0 => {
                // Degree-3 Schur + weighted square synthesis
                let w1 = rng.range_i64(2, 7);
                let w2 = rng.range_i64(1, w1);
                let g = gcd_i64(w1, w2);
                let (w1, w2) = (w1 / g, w2 / g);
                let lhs_abc = 3 * w1 - 6 * w2;
                let rhs = w1 - w2;
                let lhs_str = if lhs_abc == 0 {
                    format!(
                        "{w1}*(a^3 + b^3 + c^3) / (a^2*b + a*b^2 + b^2*c + b*c^2 + c^2*a + c*a^2)"
                    )
                } else if lhs_abc > 0 {
                    format!(
                        "({w1}*(a^3 + b^3 + c^3) + {lhs_abc}*a*b*c) / (a^2*b + a*b^2 + b^2*c + b*c^2 + c^2*a + c*a^2)"
                    )
                } else {
                    let abs_c = -lhs_abc;
                    format!(
                        "({w1}*(a^3 + b^3 + c^3) - {abs_c}*a*b*c) / (a^2*b + a*b^2 + b^2*c + b*c^2 + c^2*a + c*a^2)"
                    )
                };
                templates.push(CertFirstTemplate {
                    id: format!("cf_schur3_{w1}_{w2}"),
                    family: "cf_schur3_3v".into(),
                    variables: vec!["a".into(), "b".into(), "c".into()],
                    assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
                    goal: format!("{lhs_str} >= {rhs}"),
                    sharp_const: rhs.to_string(),
                });
            }
            1 => {
                // Degree-4 multi-zero synthesis vanishing at (1,1,1), (1,1,0), (1,0,0)
                let w1 = rng.range_i64(2, 6);
                let w2 = rng.range_i64(1, w1);
                let g = gcd_i64(w1, w2);
                let (w1, w2) = (w1 / g, w2 / g);
                let c_ab3 = w1 - w2;
                let c_a2b2 = 2 * w2;
                templates.push(CertFirstTemplate {
                    id: format!("cf_multizero4_{w1}_{w2}"),
                    family: "cf_multizero4_3v".into(),
                    variables: vec!["a".into(), "b".into(), "c".into()],
                    assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
                    goal: format!(
                        "({w1}*(a^4 + b^4 + c^4) + {w1}*a*b*c*(a + b + c)) / ({c_ab3}*(a^3*b + a*b^3 + b^3*c + b*c^3 + c^3*a + c*a^3) + {c_a2b2}*(a^2*b^2 + b^2*c^2 + c^2*a^2)) >= 1"
                    ),
                    sharp_const: "1".into(),
                });
            }
            2 => {
                // Degree-4 Schur4 + pairwise-square synthesis
                let w1 = rng.range_i64(2, 6);
                let w2 = rng.range_i64(1, 5);
                let g = gcd_i64(w1, w2);
                let (w1, w2) = (w1 / g, w2 / g);
                let c_abc = w1 - 2 * w2;
                let abc_part = if c_abc == 0 {
                    String::new()
                } else if c_abc > 0 {
                    format!(" + {c_abc}*a*b*c*(a + b + c)")
                } else {
                    let abs_c = -c_abc;
                    format!(" - {abs_c}*a*b*c*(a + b + c)")
                };
                templates.push(CertFirstTemplate {
                    id: format!("cf_schur4_sq_{w1}_{w2}"),
                    family: "cf_schur4_sq_3v".into(),
                    variables: vec!["a".into(), "b".into(), "c".into()],
                    assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
                    goal: format!(
                        "({w1}*(a^4 + b^4 + c^4) + {}*(a^2*b^2 + b^2*c^2 + c^2*a^2){abc_part}) / (a^3*b + a*b^3 + b^3*c + b*c^3 + c^3*a + c*a^3) >= {w1}",
                        2 * w2
                    ),
                    sharp_const: w1.to_string(),
                });
            }
            3 => {
                // Non-symmetric cyclic degree-3 synthesis:
                // `w1 * sum_cyc a*(a-b)^2 + w2 * Schur3 >= 0`
                // `sum_cyc a*(a-b)^2 = sum a^3 - 2*sum_cyc a^2*b + sum_cyc a*b^2`
                let w1 = rng.range_i64(1, 5);
                let w2 = rng.range_i64(1, 5);
                let g = gcd_i64(w1, w2);
                let (w1, w2) = (w1 / g, w2 / g);
                let c_a3 = w1 + w2;
                let c_ab2 = w1 - w2; // coefficient on LHS for a*b^2 + b*c^2 + c*a^2
                let c_a2b = 2 * w1 + w2; // coefficient on RHS for a^2*b + b^2*c + c^2*a
                let c_abc = 3 * w2;
                let mid = if c_ab2 == 0 {
                    String::new()
                } else if c_ab2 > 0 {
                    format!(" + {c_ab2}*(a*b^2 + b*c^2 + c*a^2)")
                } else {
                    let abs_c = -c_ab2;
                    format!(" - {abs_c}*(a*b^2 + b*c^2 + c*a^2)")
                };
                templates.push(CertFirstTemplate {
                    id: format!("cf_cyc3_asym_{w1}_{w2}"),
                    family: "cf_cyc3_asym_3v".into(),
                    variables: vec!["a".into(), "b".into(), "c".into()],
                    assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
                    goal: format!(
                        "({c_a3}*(a^3 + b^3 + c^3) + {c_abc}*a*b*c{mid}) / (a^2*b + b^2*c + c^2*a) >= {c_a2b}"
                    ),
                    sharp_const: c_a2b.to_string(),
                });
            }
            _ => {
                // 4-variable cyclic degree-4 multi-zero synthesis:
                // `w1 * sum_cyc a^2*(a-b)^2 + w2 * sum_cyc (a-c)^2*(b-d)^2 >= 0`
                // Rewrite `w1*(sum a^4 + sum a^2*b^2 - 2*sum a^3*b) + w2*(...) >= 0` cleanly:
                // Use `w1 * sum_cyc a^2*(b-c)^2 + w2 * sum_cyc a*b*(a-b)^2 >= 0` (4-var, vanishes at (1,1,1,1)):
                // `sum_cyc a^2*(b-c)^2 = sum_cyc (a^2*b^2 + a^2*c^2 - 2*a^2*b*c)`
                // `sum_cyc a*b*(a-b)^2 = sum_cyc (a^3*b + a*b^3 - 2*a^2*b^2)`
                let w1 = rng.range_i64(1, 4);
                let w2 = rng.range_i64(1, 4);
                let g = gcd_i64(w1, w2);
                let (w1, w2) = (w1 / g, w2 / g);
                let c_ab2 = w1 - 2 * w2;
                let extra_ab2 = if c_ab2 == 0 {
                    String::new()
                } else if c_ab2 > 0 {
                    format!(" + {c_ab2}*(a^2*b^2 + b^2*c^2 + c^2*d^2 + d^2*a^2)")
                } else {
                    let abs_c = -c_ab2;
                    format!(" - {abs_c}*(a^2*b^2 + b^2*c^2 + c^2*d^2 + d^2*a^2)")
                };
                templates.push(CertFirstTemplate {
                    id: format!("cf_cyc4_deg4_{w1}_{w2}"),
                    family: "cf_cyc4_deg4_4v".into(),
                    variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
                    assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into(), "d > 0".into()],
                    goal: format!(
                        "({w2}*(a^3*b + a*b^3 + b^3*c + b*c^3 + c^3*d + c*d^3 + d^3*a + d*a^3) + {}*(a^2*c^2 + b^2*d^2){extra_ab2}) / (a^2*b*c + b^2*c*d + c^2*d*a + d^2*a*b) >= {}",
                        2 * w1,
                        2 * w1
                    ),
                    sharp_const: (2 * w1).to_string(),
                });
            }
        }
    }

    let mut seen = BTreeSet::new();
    templates.retain(|t| seen.insert(t.goal.clone()));

    let strategy = BaselineStrategy;
    let limits = PolyLimits::default();
    templates
        .into_par_iter()
        .filter_map(|tpl| {
            let CertFirstTemplate {
                id,
                family,
                variables,
                assumptions,
                goal: goal_str,
                sharp_const,
            } = tpl;
            let goal = parse_relation(&goal_str).ok()?;
            let rhs_val = goal.rhs.eval_f64(&BTreeMap::new())?;
            let domain = if variables.len() == 4 {
                DomainKind::PosHomog4
            } else {
                DomainKind::PosHomog3
            };
            // Dynamically verify equality points instead of trusting hardcoded labels
            let eq_pts =
                detect_expr_equality_points(&goal.lhs, rhs_val, &variables, domain, false, None);
            if eq_pts.is_empty() {
                return None;
            }
            let ast_nodes = count_rel_nodes(&goal);
            let parsed_assump: Result<Vec<_>, _> =
                assumptions.iter().map(|s| parse_relation(s)).collect();
            let problem = Problem {
                variables,
                assumptions: parsed_assump.ok()?,
                goal,
            };
            match strategy.solve(&problem, cfg) {
                SolveOutcome::Proved(cert) => {
                    if verify_proof(&problem, &cert, limits).is_ok() {
                        let cert_steps = count_cert_steps(&cert);
                        if cert_steps <= 3 {
                            return None;
                        }
                        let interestingness = compute_interestingness(
                            ast_nodes,
                            cert_steps,
                            eq_pts.len(),
                            false,
                            false,
                            problem.variables.len(),
                        );
                        Some(EvoInequality {
                            id,
                            pipeline: "certificate_first_multizero".to_string(),
                            family,
                            variables: problem.variables,
                            assumptions,
                            goal: goal_str,
                            sharp_constant: sharp_const,
                            equality_points: eq_pts,
                            ast_nodes,
                            cert_steps,
                            interestingness,
                            evidence: EvidenceLevel::Proved,
                            literature_checked: false,
                            cert,
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        })
        .collect()
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

/// Evaluate a parsed inequality `LHS >= RHS` as normalized ratio `LHS(p) / RHS(p)` on a probe point.
fn eval_normalized_expr(lhs: &Expr, rhs_val: f64, vars: &[String], pt: &[f64]) -> Option<f64> {
    if rhs_val.abs() <= 1e-12 {
        return None;
    }
    let env: BTreeMap<String, f64> = vars.iter().cloned().zip(pt.iter().copied()).collect();
    let v = lhs.eval_f64(&env)?;
    let ratio = v / rhs_val;
    ratio.is_finite().then_some(ratio)
}

struct DomSignature {
    vars: Vec<String>,
    assumptions: Vec<String>,
    vals: Vec<f64>,
}

/// Prune proved inequalities that are strictly dominated by another proved inequality
/// in the same domain/variable space (`G1(p) <= G2(p)` for all probes and strictly `<` somewhere).
fn prune_dominated(items: Vec<EvoInequality>) -> (Vec<EvoInequality>, usize) {
    let mut signatures: Vec<Option<DomSignature>> = Vec::with_capacity(items.len());

    for item in &items {
        let domain = if item.assumptions.iter().any(|a| a.contains("a*b*c = 1")) {
            DomainKind::ProdOne3
        } else if item.assumptions.iter().any(|a| a.contains("a + b + c = 3")) {
            DomainKind::SumThree3
        } else if item.variables.len() == 4 {
            DomainKind::PosHomog4
        } else if item.variables.len() == 5 {
            DomainKind::PosHomog5
        } else {
            DomainKind::PosHomog3
        };
        let pool = default_pool_for_domain(domain);
        let sig = parse_relation(&item.goal).ok().and_then(|rel| {
            let rhs_val = rel.rhs.eval_f64(&BTreeMap::new())?;
            let mut vals = Vec::with_capacity(pool.len());
            for p in &pool {
                vals.push(eval_normalized_expr(&rel.lhs, rhs_val, &item.variables, p)?);
            }
            Some(DomSignature {
                vars: item.variables.clone(),
                assumptions: item.assumptions.clone(),
                vals,
            })
        });
        signatures.push(sig);
    }

    let mut keep = vec![true; items.len()];
    let mut pruned = 0usize;
    for i in 0..items.len() {
        let Some(sig_i) = &signatures[i] else {
            continue;
        };
        // Drop pure identities where LHS/RHS == 1.0 on every probe point (not a genuine inequality)
        if sig_i.vals.iter().all(|&v| (v - 1.0).abs() < 1e-6) {
            keep[i] = false;
            pruned += 1;
            continue;
        }
        for j in 0..items.len() {
            if i == j || !keep[j] {
                continue;
            }
            let Some(sig_j) = &signatures[j] else {
                continue;
            };
            if sig_i.vars != sig_j.vars
                || sig_i.assumptions != sig_j.assumptions
                || sig_i.vals.len() != sig_j.vals.len()
            {
                continue;
            }
            // Check if `j` dominates `i`: `vals_j[k] <= vals_i[k]` for all k,
            // OR `j` is semantically identical to `i` (e.g. scalar multiple) with simpler/earlier form.
            let mut all_le = true;
            let mut some_lt = false;
            for (&vi, &vj) in sig_i.vals.iter().zip(sig_j.vals.iter()) {
                if vj > vi + 1e-7 {
                    all_le = false;
                    break;
                }
                if vj + 1e-4 < vi {
                    some_lt = true;
                }
            }
            let same_fn_prefer_j = all_le
                && !some_lt
                && (items[j].ast_nodes < items[i].ast_nodes
                    || (items[j].ast_nodes == items[i].ast_nodes && j < i));
            if (all_le && some_lt) || same_fn_prefer_j {
                keep[i] = false;
                pruned += 1;
                break;
            }
        }
    }

    let kept = items
        .into_iter()
        .zip(keep)
        .filter_map(|(item, k)| k.then_some(item))
        .collect();
    (kept, pruned)
}

/// Run Pipeline 4.1 (10-family Evolutionary Conjecture-Refutation) + Pipeline 4.2
/// (5-family Multi-Zero Certificate-First Synthesis) with dominance pruning and per-family diversity capping.
pub fn discover_evo_inequalities(
    budget: &EvoDiscoveryBudget,
) -> (Vec<EvoInequality>, EvoDiscoveryStats) {
    let mut stats = EvoDiscoveryStats::default();
    let mut rng = Rng64::new(budget.seed);

    let mut pools: BTreeMap<DomainKind, Vec<Vec<f64>>> = BTreeMap::new();
    for d in [
        DomainKind::PosHomog3,
        DomainKind::PosHomog4,
        DomainKind::PosHomog5,
        DomainKind::ProdOne3,
        DomainKind::SumThree3,
    ] {
        pools.insert(d, default_pool_for_domain(d));
    }

    let mut population: Vec<Gene> = Vec::with_capacity(budget.population_size);
    for _ in 0..budget.population_size {
        population.push(Gene::random(&mut rng));
    }

    let mut visited_genes: BTreeSet<Gene> = BTreeSet::new();
    let mut top_screened: Vec<ScreenedCandidate> = Vec::new();

    for _gen in 0..budget.generations {
        let mut gen_scored: Vec<(f64, Gene)> = Vec::new();

        for gene in &population {
            if !visited_genes.insert(*gene) {
                continue;
            }
            stats.candidates_evaluated += 1;
            let domain = gene.domain();
            let Some(pool) = pools.get(&domain) else {
                continue;
            };
            let Some((inf_val, minimizer)) = refine_infimum(*gene, pool) else {
                stats.counterexample_filtered += 1;
                continue;
            };

            // Dynamic Adversarial Cutting-Plane update: record novel killer minimizers
            if let Some(pool_mut) = pools.get_mut(&domain)
                && pool_mut.len() < 48
            {
                let far = pool_mut.iter().all(|p| {
                    p.iter()
                        .zip(&minimizer)
                        .map(|(a, b)| (a - b).abs())
                        .sum::<f64>()
                        > 0.15
                });
                if far {
                    pool_mut.push(minimizer.clone());
                }
            }

            let Some(sharp_const) = snap_exact_constant(inf_val, gene.has_radical()) else {
                stats.counterexample_filtered += 1;
                continue;
            };
            // Verify equality points against the EXACT snapped constant (not raw float inf_val)
            let Some(c_exact) = parse(&sharp_const)
                .ok()
                .and_then(|e| e.eval_f64(&BTreeMap::new()))
            else {
                stats.counterexample_filtered += 1;
                continue;
            };
            let eq_pts = detect_equality_points(*gene, c_exact, &minimizer);
            if eq_pts.is_empty() {
                stats.counterexample_filtered += 1;
                continue;
            }
            if eq_pts.len() >= 2 {
                stats.balanced_multi_point += 1;
            }

            let pre_score = 15.0 * (eq_pts.len() as f64)
                + if gene.has_radical() { 10.0 } else { 0.0 }
                + if gene.is_constrained() { 9.0 } else { 0.0 }
                + match gene.num_vars() {
                    4 => 12.0,
                    5.. => 18.0,
                    _ => 0.0,
                }
                + if matches!(
                    gene,
                    Gene::HybridBalanced3 { .. }
                        | Gene::CycCubic3 { .. }
                        | Gene::NestedRad3 { .. }
                        | Gene::AsymWeighted3 { .. }
                ) {
                    8.0
                } else {
                    0.0
                };
            gen_scored.push((pre_score, *gene));
            top_screened.push(ScreenedCandidate {
                gene: *gene,
                sharp_const,
                c_f64: inf_val,
                equality_points: eq_pts,
                pre_score,
            });
        }

        // Diverse elite selection across families + mutation + crossover
        gen_scored.sort_by(|a, b| b.0.total_cmp(&a.0));
        let elites: Vec<Gene> = gen_scored
            .into_iter()
            .take(budget.population_size / 3)
            .map(|(_, g)| g)
            .collect();
        let mut next_pop = Vec::with_capacity(budget.population_size);
        for e in &elites {
            next_pop.push(e.mutate(&mut rng));
        }
        if elites.len() >= 2 {
            while next_pop.len() < (budget.population_size * 2) / 3 {
                let p1 = elites[rng.range_usize(0, elites.len())];
                let p2 = elites[rng.range_usize(0, elites.len())];
                next_pop.push(p1.crossover(p2, &mut rng).mutate(&mut rng));
            }
        }
        while next_pop.len() < budget.population_size {
            next_pop.push(Gene::random(&mut rng));
        }
        population = next_pop;
    }

    // Balanced quota across families when selecting candidates to prove, so all 10 worlds get proved!
    top_screened.sort_by(|a, b| {
        b.pre_score
            .total_cmp(&a.pre_score)
            .then_with(|| a.gene.cmp(&b.gene))
    });
    let mut by_fam: BTreeMap<&'static str, Vec<ScreenedCandidate>> = BTreeMap::new();
    for cand in top_screened {
        by_fam
            .entry(cand.gene.family_name())
            .or_default()
            .push(cand);
    }
    let mut selected_to_prove: Vec<ScreenedCandidate> =
        Vec::with_capacity(budget.max_prove_attempts);
    let mut round = 0usize;
    while selected_to_prove.len() < budget.max_prove_attempts {
        let mut added = false;
        for cands in by_fam.values() {
            if let Some(c) = cands.get(round) {
                selected_to_prove.push(c.clone());
                added = true;
                if selected_to_prove.len() >= budget.max_prove_attempts {
                    break;
                }
            }
        }
        if !added {
            break;
        }
        round += 1;
    }
    stats.prove_attempts = selected_to_prove.len();

    let cfg = ProverConfig::default();
    let threads = budget.threads.clamp(1, 48);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .ok();

    let prove_evo = || -> Vec<EvoInequality> {
        let strategy = BaselineStrategy;
        let limits = PolyLimits::default();
        selected_to_prove
            .into_par_iter()
            .enumerate()
            .filter_map(|(idx, cand)| {
                let lhs_str = cand.gene.to_expr_string();
                let goal_str = format!("{lhs_str} >= {}", cand.sharp_const);
                let goal = parse_relation(&goal_str).ok()?;
                let ast_nodes = count_rel_nodes(&goal);
                let assumptions = cand.gene.assumptions();
                let parsed_assump: Result<Vec<_>, _> =
                    assumptions.iter().map(|s| parse_relation(s)).collect();
                let problem = Problem {
                    variables: cand.gene.variables(),
                    assumptions: parsed_assump.ok()?,
                    goal,
                };
                let mut eq_pts = cand.equality_points;
                if !cand.gene.has_radical()
                    && let Ok(c_expr) = parse(&cand.sharp_const)
                    && let Ok(c_rat) = c_expr.eval_rational(&BTreeMap::new())
                    && let Ok(lhs_expr) = parse(&lhs_str)
                {
                    let ones: BTreeMap<String, BigRational> = problem
                        .variables
                        .iter()
                        .map(|v| (v.clone(), BigRational::from_integer(BigInt::from(1))))
                        .collect();
                    if lhs_expr.eval_rational(&ones).ok() == Some(c_rat) {
                        let label = match problem.variables.len() {
                            4 => "(1,1,1,1)".to_string(),
                            5 => "(1,1,1,1,1)".to_string(),
                            _ => "(1,1,1)".to_string(),
                        };
                        if !eq_pts.contains(&label) {
                            eq_pts.insert(0, label);
                        }
                    }
                }
                if cand.c_f64 <= 0.0 {
                    return None;
                }
                match strategy.solve(&problem, &cfg) {
                    SolveOutcome::Proved(cert) => {
                        if verify_proof(&problem, &cert, limits).is_ok() {
                            let cert_steps = count_cert_steps(&cert);
                            if cert_steps <= 3 {
                                return None;
                            }
                            let interestingness = compute_interestingness(
                                ast_nodes,
                                cert_steps,
                                eq_pts.len(),
                                cand.gene.has_radical(),
                                cand.gene.is_constrained(),
                                problem.variables.len(),
                            );
                            Some(EvoInequality {
                                id: format!("evo_{idx:04}"),
                                pipeline: "conjecture_refutation_evo".to_string(),
                                family: cand.gene.family_name().to_string(),
                                variables: problem.variables,
                                assumptions,
                                goal: goal_str,
                                sharp_constant: cand.sharp_const,
                                equality_points: eq_pts,
                                ast_nodes,
                                cert_steps,
                                interestingness,
                                evidence: EvidenceLevel::Proved,
                                literature_checked: false,
                                cert,
                            })
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            })
            .collect()
    };

    let (mut evo_results, cf_results) = match pool {
        Some(tp) => tp.install(|| {
            let r1 = prove_evo();
            let r2 = run_certificate_first_synthesis(budget, &cfg);
            (r1, r2)
        }),
        None => {
            let r1 = prove_evo();
            let r2 = run_certificate_first_synthesis(budget, &cfg);
            (r1, r2)
        }
    };

    stats.l0_proved = evo_results.len();
    stats.cert_first_proved = cf_results.len();
    evo_results.extend(cf_results);

    // 1. Canonical AST deduplication
    let mut seen_goals = BTreeSet::new();
    let mut deduped = Vec::new();
    for item in evo_results {
        let key = parse_relation(&item.goal)
            .map(|r| format!("{} {:?} {}", r.lhs, r.op, r.rhs))
            .unwrap_or_else(|_| item.goal.clone());
        if seen_goals.insert(key) {
            deduped.push(item);
        } else {
            stats.duplicates_dropped += 1;
        }
    }

    // 2. Semantic dominance pruning (stronger inequality prunes weaker dominated inequality!)
    let (mut undominated, pruned) = prune_dominated(deduped);
    stats.dominated_pruned = pruned;

    // 3. Rank by interestingness descending
    undominated.sort_by(|a, b| {
        b.interestingness
            .total_cmp(&a.interestingness)
            .then_with(|| b.cert_steps.cmp(&a.cert_steps))
            .then_with(|| a.ast_nodes.cmp(&b.ast_nodes))
    });

    // 4. Per-family diversity capping so no single family hogs the Top-K leaderboard
    let mut fam_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut diverse = Vec::with_capacity(budget.max_results);
    let max_per_fam = budget.max_per_family.max(1);
    for item in undominated {
        let cnt = fam_counts.entry(item.family.clone()).or_insert(0);
        if *cnt >= max_per_fam {
            stats.family_capped += 1;
            continue;
        }
        *cnt += 1;
        diverse.push(item);
        if diverse.len() >= budget.max_results {
            break;
        }
    }

    let families: BTreeSet<&str> = diverse.iter().map(|i| i.family.as_str()).collect();
    stats.distinct_families = families.len();

    for (i, item) in diverse.iter_mut().enumerate() {
        item.id = format!("disc_ineq_{:03}", i + 1);
    }

    diverse.retain(|item| {
        parse_relation(&item.goal)
            .map(|r| r.op == RelOp::Ge)
            .unwrap_or(false)
    });

    (diverse, stats)
}

/// Save discovered L0-verified inequalities to a JSONL file.
pub fn save_evo_inequalities(items: &[EvoInequality], path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all {}: {e}", parent.display()))?;
    }
    let mut buf = String::new();
    for item in items {
        let line =
            serde_json::to_string(item).map_err(|e| format!("serialize {}: {e}", item.id))?;
        buf.push_str(&line);
        buf.push('\n');
    }
    fs::write(path, buf).map_err(|e| format!("write {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::{
        EvoDiscoveryBudget, EvoInequality, Gene, discover_evo_inequalities, prune_dominated,
        snap_exact_constant,
    };
    use expr::{PolyLimits, parse_relation};
    use verify::{EvidenceLevel, Problem, ProofCert, verify_proof};

    #[test]
    fn boundary_balance_tunes_simultaneous_equality() {
        let mut g = Gene::HybridBalanced3 {
            d0: 1,
            d1: 0,
            d2: 2,
            mu_num: 0,
            mu_den: 1,
        };
        assert!(g.tune_boundary_balance());
        let v111 = g.eval_f64(&[1.0, 1.0, 1.0]).unwrap_or(0.0);
        let v110 = g.eval_f64(&[1.0, 1.0, 1e-8]).unwrap_or(1.0);
        assert!((v111 - v110).abs() < 1e-5);
    }

    #[test]
    fn constant_snapping_recognizes_rational_and_radical() {
        assert_eq!(snap_exact_constant(1.5, false).as_deref(), Some("3/2"));
        assert_eq!(
            snap_exact_constant(2.0_f64.sqrt(), true).as_deref(),
            Some("sqrt(2)")
        );
        // Must prefer exact `(3/4)*sqrt(2)` over loose rational `35/33`
        assert_eq!(
            snap_exact_constant(3.0 / (2.0 * 2.0_f64.sqrt()), true).as_deref(),
            Some("(3/4)*sqrt(2)")
        );
    }

    #[test]
    fn dominance_pruner_drops_weaker_inequality() {
        let empty_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        // Stronger: (a^2 + b^2 + c^2)/(a*b + b*c + c*a) >= 1
        // Weaker:   (2*(a^2 + b^2 + c^2) - (a*b + b*c + c*a))/(a*b + b*c + c*a) >= 1
        let strong = EvoInequality {
            id: "s".into(),
            pipeline: "test".into(),
            family: "f".into(),
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
            goal: "(a^2 + b^2 + c^2) / (a*b + b*c + c*a) >= 1".into(),
            sharp_constant: "1".into(),
            equality_points: vec!["(1,1,1)".into()],
            ast_nodes: 10,
            cert_steps: 10,
            interestingness: 20.0,
            evidence: EvidenceLevel::Proved,
            literature_checked: false,
            cert: empty_cert.clone(),
        };
        let weak = EvoInequality {
            id: "w".into(),
            goal: "(2*(a^2 + b^2 + c^2) - (a*b + b*c + c*a)) / (a*b + b*c + c*a) >= 1".into(),
            ..strong.clone()
        };
        let (kept, pruned) = prune_dominated(vec![strong, weak]);
        assert_eq!(pruned, 1);
        assert_eq!(kept.len(), 1);
        assert_eq!(kept[0].id, "s");
    }

    #[test]
    fn small_evo_discovery_produces_diverse_l0_verified_inequalities() -> Result<(), String> {
        let budget = EvoDiscoveryBudget {
            seed: 42,
            generations: 2,
            population_size: 20,
            max_prove_attempts: 16,
            max_results: 8,
            max_per_family: 2,
            cert_first_samples: 8,
            threads: 4,
        };
        let (items, stats) = discover_evo_inequalities(&budget);
        assert!(stats.candidates_evaluated > 0);
        assert!(
            !items.is_empty(),
            "expected at least one L0-proved inequality"
        );
        assert!(
            stats.distinct_families >= 2,
            "expected multiple distinct families"
        );
        let limits = PolyLimits::default();
        for item in &items {
            assert_eq!(item.evidence, EvidenceLevel::Proved);
            assert!(!item.literature_checked);
            let goal = parse_relation(&item.goal).map_err(|e| e.to_string())?;
            let assumptions: Result<Vec<_>, _> =
                item.assumptions.iter().map(|s| parse_relation(s)).collect();
            let prob = Problem {
                variables: item.variables.clone(),
                assumptions: assumptions.map_err(|e| e.to_string())?,
                goal,
            };
            verify_proof(&prob, &item.cert, limits)
                .map_err(|e| format!("replay failed for {}: {e}", item.id))?;
        }
        Ok(())
    }
}
