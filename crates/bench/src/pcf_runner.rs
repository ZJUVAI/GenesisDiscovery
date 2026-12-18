//! Suite 3 (Constants & PCF) benchmark runner, independent L0 replayer, and leak-free discovery.

use prover::{PcfDiscoveryBudget, PcfSolveOutcome, discover_pcfs, solve_pcf};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::time::Instant;
use verify::{
    EvidenceLevel, PcfDisproofCert, PcfGoal, PcfProofCert, verify_pcf_disproof, verify_pcf_proof,
};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PcfBenchItem {
    pub id: String,
    pub suite: String,
    pub category: String,
    pub expected: String,
    pub tags: Vec<String>,
    pub goal: PcfGoal,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PcfSolutionRecord {
    pub id: String,
    pub suite: String,
    pub category: String,
    pub evidence: EvidenceLevel,
    pub goal: PcfGoal,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<PcfProofCert>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub disproof: Option<PcfDisproofCert>,
    pub elapsed_ms: u64,
}

#[derive(Debug, Clone)]
pub struct PcfItemOutcome {
    pub category: String,
    pub evidence: EvidenceLevel,
    pub false_proof: bool,
    pub elapsed_ms: u64,
    pub solution: Option<PcfSolutionRecord>,
}

pub fn load_pcf_items(path: &Path) -> Result<Vec<PcfBenchItem>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let mut items = Vec::new();
    for (line_no, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: PcfBenchItem = serde_json::from_str(trimmed)
            .map_err(|e| format!("{}:{}: {e}", path.display(), line_no + 1))?;
        items.push(item);
    }
    Ok(items)
}

pub fn run_pcf_benchmark(
    items: &[PcfBenchItem],
    threads: usize,
) -> Result<Vec<PcfItemOutcome>, String> {
    let n_threads = threads.clamp(1, 48);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(n_threads)
        .build()
        .map_err(|e| format!("failed to build rayon thread pool: {e}"))?;

    let outcomes = pool.install(|| {
        items
            .par_iter()
            .map(|item| {
                let started = Instant::now();
                match solve_pcf(&item.goal) {
                    PcfSolveOutcome::Proved(cert) => {
                        let elapsed_ms = started.elapsed().as_millis() as u64;
                        let verified_ok = verify_pcf_proof(&item.goal, &cert).is_ok();
                        let false_proof = !verified_ok || item.expected == "disproved";
                        let solution = verified_ok.then(|| PcfSolutionRecord {
                            id: item.id.clone(),
                            suite: item.suite.clone(),
                            category: item.category.clone(),
                            evidence: EvidenceLevel::Proved,
                            goal: item.goal.clone(),
                            proof: Some(cert),
                            disproof: None,
                            elapsed_ms,
                        });
                        PcfItemOutcome {
                            category: item.category.clone(),
                            evidence: if verified_ok {
                                EvidenceLevel::Proved
                            } else {
                                EvidenceLevel::Unknown
                            },
                            false_proof,
                            elapsed_ms,
                            solution,
                        }
                    }
                    PcfSolveOutcome::Disproved(dcert) => {
                        let elapsed_ms = started.elapsed().as_millis() as u64;
                        let verified_ok = verify_pcf_disproof(&item.goal, &dcert).is_ok();
                        let false_proof = !verified_ok || item.expected == "proved";
                        let solution = verified_ok.then(|| PcfSolutionRecord {
                            id: item.id.clone(),
                            suite: item.suite.clone(),
                            category: item.category.clone(),
                            evidence: EvidenceLevel::Disproved,
                            goal: item.goal.clone(),
                            proof: None,
                            disproof: Some(dcert),
                            elapsed_ms,
                        });
                        PcfItemOutcome {
                            category: item.category.clone(),
                            evidence: if verified_ok {
                                EvidenceLevel::Disproved
                            } else {
                                EvidenceLevel::Unknown
                            },
                            false_proof,
                            elapsed_ms,
                            solution,
                        }
                    }
                    PcfSolveOutcome::Unknown { .. } => PcfItemOutcome {
                        category: item.category.clone(),
                        evidence: EvidenceLevel::Unknown,
                        false_proof: false,
                        elapsed_ms: started.elapsed().as_millis() as u64,
                        solution: None,
                    },
                }
            })
            .collect()
    });
    Ok(outcomes)
}

pub fn write_pcf_solutions(outcomes: &[PcfItemOutcome], out_path: &Path) -> Result<usize, String> {
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    let mut buf = String::new();
    let mut count = 0usize;
    for o in outcomes {
        if let Some(sol) = &o.solution {
            let line = serde_json::to_string(sol).map_err(|e| e.to_string())?;
            buf.push_str(&line);
            buf.push('\n');
            count += 1;
        }
    }
    fs::write(out_path, buf).map_err(|e| format!("write {}: {e}", out_path.display()))?;
    Ok(count)
}

pub fn replay_pcf_solutions(path: &Path) -> Result<(usize, usize), String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let mut total = 0usize;
    let mut passed = 0usize;
    for (line_no, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        total += 1;
        let rec: PcfSolutionRecord = serde_json::from_str(trimmed)
            .map_err(|e| format!("{}:{}: {e}", path.display(), line_no + 1))?;
        let ok = match rec.evidence {
            EvidenceLevel::Proved => rec
                .proof
                .as_ref()
                .is_some_and(|c| verify_pcf_proof(&rec.goal, c).is_ok()),
            EvidenceLevel::Disproved => rec
                .disproof
                .as_ref()
                .is_some_and(|d| verify_pcf_disproof(&rec.goal, d).is_ok()),
            _ => false,
        };
        if !ok {
            return Err(format!("PCF replay FAILED for {}", rec.id));
        }
        passed += 1;
    }
    Ok((passed, total))
}

pub fn render_pcf_scoreboard(outcomes: &[PcfItemOutcome]) -> String {
    let total = outcomes.len();
    let proved = outcomes
        .iter()
        .filter(|o| o.evidence == EvidenceLevel::Proved)
        .count();
    let disproved = outcomes
        .iter()
        .filter(|o| o.evidence == EvidenceLevel::Disproved)
        .count();
    let unknown = total - proved - disproved;
    let false_proofs = outcomes.iter().filter(|o| o.false_proof).count();

    let mut times: Vec<u64> = outcomes.iter().map(|o| o.elapsed_ms).collect();
    times.sort_unstable();
    let p50 = times.get(total / 2).copied().unwrap_or(0);
    let p95 = times.get((total * 95) / 100).copied().unwrap_or(0);

    let mut by_cat: BTreeMap<String, (usize, usize, usize, usize)> = BTreeMap::new();
    for o in outcomes {
        let e = by_cat.entry(o.category.clone()).or_insert((0, 0, 0, 0));
        e.0 += 1;
        match o.evidence {
            EvidenceLevel::Proved => e.1 += 1,
            EvidenceLevel::Disproved => e.2 += 1,
            _ => e.3 += 1,
        }
    }

    let mut out = String::new();
    out.push_str("# GenesisDiscovery Suite 3 (Constants & PCF) Scoreboard\n\n");
    out.push_str(&format!("- **Total**: {total}\n"));
    out.push_str(&format!(
        "- **False Proofs (Red Line = 0)**: {false_proofs}\n"
    ));
    out.push_str(&format!(
        "- **Proved**: {proved} ({:.1}%)\n",
        100.0 * proved as f64 / total.max(1) as f64
    ));
    out.push_str(&format!(
        "- **Disproved**: {disproved} ({:.1}%)\n",
        100.0 * disproved as f64 / total.max(1) as f64
    ));
    out.push_str(&format!(
        "- **Unknown**: {unknown} ({:.1}%)\n",
        100.0 * unknown as f64 / total.max(1) as f64
    ));
    out.push_str(&format!(
        "- **Latency**: P50 = {p50} ms, P95 = {p95} ms\n\n"
    ));
    out.push_str("## By Category\n\n| Category | Total | Proved | Disproved | Unknown |\n| --- | ---: | ---: | ---: | ---: |\n");
    for (cat, (t, p, d, u)) in by_cat {
        out.push_str(&format!("| {cat} | {t} | {p} | {d} | {u} |\n"));
    }
    out
}

pub fn run_pcf_discover(out_path: &Path) -> Result<(usize, usize), String> {
    let budget = PcfDiscoveryBudget::default();
    let discovered = discover_pcfs(&budget);
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    let mut buf = String::new();
    let mut proved = 0usize;
    let mut numeric = 0usize;
    for d in &discovered {
        match d.evidence {
            EvidenceLevel::Proved => proved += 1,
            EvidenceLevel::Numeric => numeric += 1,
            _ => {}
        }
        let line = serde_json::to_string(d).map_err(|e| e.to_string())?;
        buf.push_str(&line);
        buf.push('\n');
    }
    fs::write(out_path, buf).map_err(|e| format!("write {}: {e}", out_path.display()))?;
    Ok((proved, numeric))
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use verify::{Pcf, UniPoly};

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn pcf(b0: BigRational, a: &[i64], b: &[i64]) -> Pcf {
        Pcf {
            b0,
            a1: None,
            b1: None,
            a: UniPoly::from_i64(a),
            b: UniPoly::from_i64(b),
        }
    }

    fn euler_pcf(c0: BigRational, u: &[i64], v: &[i64]) -> Pcf {
        let up = UniPoly::from_i64(u);
        let vp = UniPoly::from_i64(v);
        let vp_prev = vp.shift(-1).unwrap();
        Pcf {
            b0: c0,
            a1: Some(up.eval_i64(1)),
            b1: Some(vp.eval_i64(1)),
            a: up.mul(&vp_prev).unwrap().neg(),
            b: vp.add(&up),
        }
    }

    /// Exact value-preserving polynomial equivalence transform:
    /// `a1' = c(1)*a1`, `b1' = c(1)*b1`, and for `n >= 2`: `a'(n) = c(n-1)*c(n)*a(n)`, `b'(n) = c(n)*b(n)`.
    fn poly_scale_pcf(base: &Pcf, c: &UniPoly) -> Pcf {
        let c_prev = c.shift(-1).unwrap();
        let a1 = Some(base.eval_a(1) * c.eval_i64(1));
        let b1 = Some(base.eval_b(1) * c.eval_i64(1));
        Pcf {
            b0: base.b0.clone(),
            a1,
            b1,
            a: base.a.mul(&c_prev).unwrap().mul(c).unwrap(),
            b: base.b.mul(c).unwrap(),
        }
    }

    #[test]
    #[ignore]
    fn generate_suite3_constants_jsonl() {
        let mut items: Vec<PcfBenchItem> = Vec::new();
        let mut add = |id: &str, cat: &str, expected: &str, tags: &[&str], goal: PcfGoal| {
            items.push(PcfBenchItem {
                id: id.to_string(),
                suite: "suite3_constants".to_string(),
                category: cat.to_string(),
                expected: expected.to_string(),
                tags: tags.iter().map(|s| (*s).to_string()).collect(),
                goal,
            });
        };

        // --- 1. 10 Soundness Traps (must be Disproved with 0 false proofs) ---
        add(
            "s3_trap_01_sqrt2_near",
            "soundness_trap",
            "disproved",
            &["trap", "near_true", "quadratic"],
            PcfGoal::EqualsExpr {
                pcf: pcf(rat(1, 1), &[1], &[2]),
                target: expr::parse("sqrt(2) + 1/100000").unwrap(),
            },
        );
        add(
            "s3_trap_02_phi_near",
            "soundness_trap",
            "disproved",
            &["trap", "near_true", "quadratic"],
            PcfGoal::EqualsExpr {
                pcf: pcf(rat(1, 1), &[1], &[1]),
                target: expr::parse("(1 + sqrt(5))/2 - 1/10000").unwrap(),
            },
        );
        add(
            "s3_trap_03_sqrt3_wrong_sign",
            "soundness_trap",
            "disproved",
            &["trap", "sign_trap", "quadratic"],
            PcfGoal::EqualsExpr {
                pcf: pcf(rat(1, 1), &[2], &[2]),
                target: expr::parse("1 - sqrt(3)").unwrap(),
            },
        );
        add(
            "s3_trap_04_sqrt5_rational_approx",
            "soundness_trap",
            "disproved",
            &["trap", "near_true", "quadratic"],
            PcfGoal::EqualsExpr {
                pcf: pcf(rat(2, 1), &[1], &[4]),
                target: expr::parse("682/305").unwrap(),
            },
        );
        add(
            "s3_trap_05_scale_wrong_a",
            "soundness_trap",
            "disproved",
            &["trap", "mobius"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[2], &[2]),
                pcf2: pcf(rat(0, 1), &[1], &[1]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        add(
            "s3_trap_06_mobius_wrong_offset",
            "soundness_trap",
            "disproved",
            &["trap", "mobius"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(2, 1), &[1, 1], &[1, 2]),
                pcf2: pcf(rat(1, 1), &[1, 1], &[1, 2]),
                alpha: rat(1, 1),
                beta: rat(2, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        add(
            "s3_trap_07_brouncker_wrong_const",
            "soundness_trap",
            "disproved",
            &["trap", "brouncker"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(1, 1), &[1, -2, 4], &[2]),
                pcf2: pcf(rat(1, 1), &[1, 2, 4], &[2]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        add(
            "s3_trap_08_poly_scale_bad_deg",
            "soundness_trap",
            "disproved",
            &["trap", "gauge"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[0, 0, 1], &[0, 1]),
                pcf2: pcf(rat(0, 1), &[1], &[1]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        add(
            "s3_trap_09_brouncker_wrong_b0",
            "soundness_trap",
            "disproved",
            &["trap", "brouncker"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[1, -4, 4], &[2]),
                pcf2: pcf(rat(1, 1), &[1, -4, 4], &[2]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        add(
            "s3_trap_10_sqrt7_perturbed",
            "soundness_trap",
            "disproved",
            &["trap", "near_true", "quadratic"],
            PcfGoal::EqualsExpr {
                pcf: pcf(rat(2, 1), &[3], &[4]),
                target: expr::parse("sqrt(7) + 1/50000").unwrap(),
            },
        );

        // --- 2. 10 Exact Quadratic Constant PCFs ---
        let quads: &[(&str, i64, i64, i64, &str)] = &[
            ("s3_quad_01_phi", 1, 1, 1, "(1 + sqrt(5))/2"),
            ("s3_quad_02_sqrt2", 1, 1, 2, "sqrt(2)"),
            ("s3_quad_03_sqrt3", 1, 2, 2, "sqrt(3)"),
            ("s3_quad_04_sqrt5", 2, 1, 4, "sqrt(5)"),
            ("s3_quad_05_sqrt7", 2, 3, 4, "sqrt(7)"),
            ("s3_quad_06_sqrt10", 3, 1, 6, "sqrt(10)"),
            ("s3_quad_07_sqrt11", 3, 2, 6, "sqrt(11)"),
            ("s3_quad_08_silver", 2, 1, 2, "1 + sqrt(2)"),
            ("s3_quad_09_bronze", 3, 1, 3, "(3 + sqrt(13))/2"),
            ("s3_quad_10_q17", 2, 4, 1, "(3 + sqrt(17))/2"),
        ];
        for &(id, b0, a, b, expr_s) in quads {
            add(
                id,
                "constant_quadratic",
                "proved",
                &["pcf", "quadratic"],
                PcfGoal::EqualsExpr {
                    pcf: pcf(rat(b0, 1), &[a], &[b]),
                    target: expr::parse(expr_s).unwrap(),
                },
            );
        }

        // --- 3. 10 Euler Series <-> PCF Identities (Direct + Gauge-Scaled) ---
        // e = 1 + sum_{k=1}^inf 1/k!  => u(n) = 1, v(n) = n
        add(
            "s3_euler_01_e",
            "euler_series",
            "proved",
            &["pcf", "euler", "e"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[1], &[0, 1]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[1]),
                v: UniPoly::from_i64(&[0, 1]),
            },
        );
        // e - 1 scaled by c(n) = 2
        add(
            "s3_euler_02_e_scaled",
            "euler_series",
            "proved",
            &["pcf", "euler", "gauge", "e"],
            PcfGoal::EqualsEulerSeries {
                pcf: poly_scale_pcf(
                    &euler_pcf(rat(0, 1), &[1], &[0, 1]),
                    &UniPoly::from_i64(&[2]),
                ),
                c0: rat(0, 1),
                u: UniPoly::from_i64(&[1]),
                v: UniPoly::from_i64(&[0, 1]),
            },
        );
        // ln(2) = sum_{k=1}^inf (-1)^(k-1)/k  => c0=0, u(1)=1, u(n)=-(n-1), v(n)=n?
        // Using exact u(n) = 1 - n for n >= 2: write ln(2) = 1 - sum_{k=1}^inf prod (-k/(k+1))
        // i.e. c0 = 1, u(n) = -n, v(n) = n + 1 => partial sum 1 - 1/2 + 1/3 - 1/4 + ... = ln(2)!
        add(
            "s3_euler_03_ln2",
            "euler_series",
            "proved",
            &["pcf", "euler", "ln2"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[0, -1], &[1, 1]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[0, -1]),
                v: UniPoly::from_i64(&[1, 1]),
            },
        );
        // ln(2) polynomial-scaled by c(n) = n + 1!
        add(
            "s3_euler_04_ln2_poly_scaled",
            "euler_series",
            "proved",
            &["pcf", "euler", "gauge", "ln2"],
            PcfGoal::EqualsEulerSeries {
                pcf: poly_scale_pcf(
                    &euler_pcf(rat(1, 1), &[0, -1], &[1, 1]),
                    &UniPoly::from_i64(&[1, 1]),
                ),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[0, -1]),
                v: UniPoly::from_i64(&[1, 1]),
            },
        );
        // pi/4 = 1 - 1/3 + 1/5 - 1/7 + ... (Leibniz / Brouncker!): c0=1, u(n)=-(2n-1), v(n)=2n+1
        add(
            "s3_euler_05_pi_over_4_brouncker",
            "euler_series",
            "proved",
            &["pcf", "euler", "pi", "brouncker"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[1, -2], &[1, 2]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[1, -2]),
                v: UniPoly::from_i64(&[1, 2]),
            },
        );
        // arctan(1/2) = 1/2 * (1 - 1/(3*4) + 1/(5*16) - ...): c0=1/2, u(n)=-(2n-1), v(n)=4*(2n+1)
        add(
            "s3_euler_06_atan_half",
            "euler_series",
            "proved",
            &["pcf", "euler", "arctan"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 2), &[1, -2], &[4, 8]),
                c0: rat(1, 2),
                u: UniPoly::from_i64(&[1, -2]),
                v: UniPoly::from_i64(&[4, 8]),
            },
        );
        // zeta(2) = pi^2/6 = 1 + sum_{k=1}^inf 1/(k+1)^2: c0=1, u(n)=n^2, v(n)=(n+1)^2
        add(
            "s3_euler_07_zeta2",
            "euler_series",
            "proved",
            &["pcf", "euler", "zeta2"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[0, 0, 1], &[1, 2, 1]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[0, 0, 1]),
                v: UniPoly::from_i64(&[1, 2, 1]),
            },
        );
        // Catalan's constant G = 1 - 1/3^2 + 1/5^2 - ...: c0=1, u(n)=-(2n-1)^2, v(n)=(2n+1)^2
        add(
            "s3_euler_08_catalan",
            "euler_series",
            "proved",
            &["pcf", "euler", "catalan"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[-1, 4, -4], &[1, 4, 4]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[-1, 4, -4]),
                v: UniPoly::from_i64(&[1, 4, 4]),
            },
        );
        // zeta(3) = 1 + sum_{k=1}^inf 1/(k+1)^3: c0=1, u(n)=n^3, v(n)=(n+1)^3
        add(
            "s3_euler_09_zeta3",
            "euler_series",
            "proved",
            &["pcf", "euler", "zeta3"],
            PcfGoal::EqualsEulerSeries {
                pcf: euler_pcf(rat(1, 1), &[0, 0, 0, 1], &[1, 3, 3, 1]),
                c0: rat(1, 1),
                u: UniPoly::from_i64(&[0, 0, 0, 1]),
                v: UniPoly::from_i64(&[1, 3, 3, 1]),
            },
        );
        // ln(3/2) = 1/2 - 1/(2*4) + 1/(3*8) - ...: c0=1/2, u(n)=-n, v(n)=2*(n+1)
        add(
            "s3_euler_10_ln_3_2_scaled",
            "euler_series",
            "proved",
            &["pcf", "euler", "gauge", "ln"],
            PcfGoal::EqualsEulerSeries {
                pcf: poly_scale_pcf(
                    &euler_pcf(rat(1, 2), &[0, -1], &[2, 2]),
                    &UniPoly::from_i64(&[3]),
                ),
                c0: rat(1, 2),
                u: UniPoly::from_i64(&[0, -1]),
                v: UniPoly::from_i64(&[2, 2]),
            },
        );

        // --- 4. 10 Exact Matrix Gauge / Scaling / Bauer-Muir / Mobius Equivalences ---
        // Constant scaling s = 2 on a(n) = n^2, b(n) = 2n+1
        let base_ln2 = pcf(rat(0, 1), &[0, 0, 1], &[1, 2]);
        add(
            "s3_gauge_01_const_scale_2",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "scaling"],
            PcfGoal::MobiusEquiv {
                pcf1: poly_scale_pcf(&base_ln2, &UniPoly::from_i64(&[2])),
                pcf2: base_ln2.clone(),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Constant scaling s = 3 with affine map y = 3x + 5!
        add(
            "s3_gauge_02_affine_scale",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "mobius"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(5, 1), &[0, 0, 9], &[3, 6]),
                pcf2: base_ln2.clone(),
                alpha: rat(3, 1),
                beta: rat(5, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Polynomial gauge c(n) = n on a(n) = 1, b(n) = 2
        let base_s2 = pcf(rat(1, 1), &[1], &[2]);
        add(
            "s3_gauge_03_poly_c_n",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "polynomial"],
            PcfGoal::MobiusEquiv {
                pcf1: Pcf {
                    b0: rat(1, 1),
                    a1: Some(rat(1, 1)),
                    b1: Some(rat(2, 1)),
                    a: UniPoly::from_i64(&[0, -1, 1]), // n*(n-1)
                    b: UniPoly::from_i64(&[0, 2]),     // 2*n
                },
                pcf2: base_s2.clone(),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Polynomial gauge c(n) = n + 1 on a(n) = n, b(n) = n + 1
        let base_e = pcf(rat(1, 1), &[0, 1], &[1, 1]);
        add(
            "s3_gauge_04_poly_c_n_plus_1",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "polynomial"],
            PcfGoal::MobiusEquiv {
                pcf1: poly_scale_pcf(&base_e, &UniPoly::from_i64(&[1, 1])),
                pcf2: base_e.clone(),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Polynomial gauge c(n) = 2n + 1 on Brouncker-type a(n) = (2n-1)^2, b(n) = 2
        let base_br = pcf(rat(1, 1), &[1, -4, 4], &[2]);
        add(
            "s3_gauge_05_poly_c_2n_plus_1",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "polynomial", "brouncker"],
            PcfGoal::MobiusEquiv {
                pcf1: poly_scale_pcf(&base_br, &UniPoly::from_i64(&[1, 2])),
                pcf2: base_br.clone(),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Polynomial gauge c(n) = 2n - 1 (value-preserving equivalence transform!)
        add(
            "s3_gauge_06_poly_c_2n_minus_1",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "polynomial"],
            PcfGoal::MobiusEquiv {
                pcf1: poly_scale_pcf(&base_ln2, &UniPoly::from_i64(&[-1, 2])),
                pcf2: base_ln2.clone(),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Exact reciprocal Mobius equivalence: y = 1 / x where x = 1 + CF(a, b)
        // If x = 1 + a1/(b1 + ...) then 1/x = 0 + 1/(1 + a1/(b1 + ...))!
        // Here test exact Mobius y = (2x + 1) / (x + 1) = 2 - 1/(x + 1) on constant scaling:
        add(
            "s3_gauge_07_mobius_shift_add",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "mobius"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(3, 1), &[0, 0, 1], &[1, 2]),
                pcf2: base_ln2.clone(),
                alpha: rat(1, 1),
                beta: rat(3, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Fractional scaling s = 1/2 on a(n) = 4*n^2, b(n) = 4*n + 2
        add(
            "s3_gauge_08_frac_scale_half",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "scaling"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[0, 0, 4], &[2, 4]),
                pcf2: base_ln2.clone(),
                alpha: rat(2, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Exact Bauer-Muir transform with constant modifier w(n) = 1 on a(n) = 2, b(n) = 1:
        // q(n) = a(n) - w(n-1)*(b(n)+w(n)) = 2 - 1*(1+1) = 0? Use a(n) = 3, b(n) = 1, w(n) = 1 => q(n) = 1!
        // Bauer-Muir gives: b0' = b0 + w(0) = 1, a'(1) = q(1) = 1, b'(1) = b(1)+w(1) = 2,
        // and for n >= 2: a'(n) = a(n-1)*q(n)/q(n-1) = 3, b'(n) = b(n)+w(n)-w(n-2)*q(n)/q(n-1) = 1+1-1 = 1!
        add(
            "s3_gauge_09_bauer_muir_const",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "bauer_muir"],
            PcfGoal::MobiusEquiv {
                pcf1: Pcf {
                    b0: rat(1, 1),
                    a1: Some(rat(1, 1)),
                    b1: Some(rat(2, 1)),
                    a: UniPoly::from_i64(&[3]),
                    b: UniPoly::from_i64(&[1]),
                },
                pcf2: pcf(rat(0, 1), &[3], &[1]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );
        // Exact non-constant Bauer-Muir transform!
        // Base PCF: a(n) = n*(n+1), b(n) = 2, w(n) = n:
        // q(n) = n*(n+1) - (n-1)*(2 + n) = n^2+n - (n^2+n-2) = 2 (constant non-zero!)
        // Bauer-Muir gives: b0' = 0 + w(0) = 0, a'(1) = q(1) = 2, b'(1) = 2 + 1 = 3,
        // for n >= 2: a'(n) = a(n-1) = (n-1)*n, b'(n) = 2 + n - (n-2) = 4!
        add(
            "s3_gauge_10_bauer_muir_poly",
            "matrix_gauge",
            "proved",
            &["pcf", "gauge", "bauer_muir", "polynomial"],
            PcfGoal::MobiusEquiv {
                pcf1: Pcf {
                    b0: rat(0, 1),
                    a1: Some(rat(2, 1)),
                    b1: Some(rat(3, 1)),
                    a: UniPoly::from_i64(&[0, -1, 1]), // n*(n-1)
                    b: UniPoly::from_i64(&[4]),
                },
                pcf2: pcf(rat(0, 1), &[0, 1, 1], &[2]),
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );

        // --- 5. 5 Index-Shift / Tail-Extraction PCF Proofs (incl. discovered `e - 2` CF!) ---
        // Discovered Euler CF: `a(n)=n+1, b(n)=n+1` equals `e - 2 = (1 - 2*y) / y` where `y = e^{-1}`!
        let e_inv_pcf = Pcf {
            b0: rat(1, 1),
            a1: Some(rat(-1, 1)),
            b1: Some(rat(1, 1)),
            a: UniPoly::from_i64(&[-1, 1]),
            b: UniPoly::from_i64(&[-1, 1]),
        };
        add(
            "s3_shift_01_euler_e_minus_2",
            "shift_gauge",
            "proved",
            &["pcf", "shift", "e", "discovered"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[1, 1], &[1, 1]),
                pcf2: e_inv_pcf.clone(),
                alpha: rat(-2, 1),
                beta: rat(1, 1),
                gamma: rat(1, 1),
                delta: rat(0, 1),
            },
        );
        // Tail extraction: `a(n)=n, b(n)=n` equals `1/(e - 1) = y / (1 - y)` where `y = e^{-1}`!
        add(
            "s3_shift_02_euler_inv_e_minus_1",
            "shift_gauge",
            "proved",
            &["pcf", "shift", "e"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[0, 1], &[0, 1]),
                pcf2: e_inv_pcf,
                alpha: rat(1, 1),
                beta: rat(0, 1),
                gamma: rat(-1, 1),
                delta: rat(1, 1),
            },
        );
        // 1-step tail of `base_ln2`: `x = a1/(b1 + y)` => `y = (a1 - b1*x)/x` (`a1=1, b1=3`).
        add(
            "s3_shift_03_ln2_tail_1",
            "shift_gauge",
            "proved",
            &["pcf", "shift", "ln2"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[1, 2, 1], &[3, 2]), // (n+1)^2, 2n+3
                pcf2: base_ln2.clone(),
                alpha: rat(-3, 1),
                beta: rat(1, 1),
                gamma: rat(1, 1),
                delta: rat(0, 1),
            },
        );
        // 1-step tail of Brouncker `x = 1 + 1/(2 + y)` => `y = (3 - 2*x)/(x - 1)`.
        add(
            "s3_shift_04_brouncker_tail_1",
            "shift_gauge",
            "proved",
            &["pcf", "shift", "brouncker", "pi"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[1, 4, 4], &[2]), // (2n+1)^2, 2
                pcf2: base_br.clone(),
                alpha: rat(-2, 1),
                beta: rat(3, 1),
                gamma: rat(1, 1),
                delta: rat(-1, 1),
            },
        );
        // 1-step tail of `sqrt(2)`: `x = 1 + 1/(2 + y)` => `y = x - 1` (self-similar!).
        add(
            "s3_shift_05_sqrt2_self_tail",
            "shift_gauge",
            "proved",
            &["pcf", "shift", "quadratic"],
            PcfGoal::MobiusEquiv {
                pcf1: pcf(rat(0, 1), &[1], &[2]),
                pcf2: base_s2,
                alpha: rat(1, 1),
                beta: rat(-1, 1),
                gamma: rat(0, 1),
                delta: rat(1, 1),
            },
        );

        // --- 6. 5 Conservative Matrix Field (CMF) Cocycle Proofs & Soundness Traps ---
        let p = |s: &str| expr::parse(s).unwrap();
        // Exact non-commutative, non-triangular CMF from unimodular `G(x,y) = [[1+xy, x], [y, 1]]`:
        add(
            "s3_cmf_01_unimodular_exact",
            "cmf_cocycle",
            "proved",
            &["cmf", "cocycle"],
            PcfGoal::CmfCocycle {
                mx: [[p("1 + y"), p("1")], [p("-y^2"), p("1 - y")]],
                my: [[p("1"), p("0")], [p("1"), p("1")]],
            },
        );
        // Exact upper-triangular shift CMF:
        add(
            "s3_cmf_02_shift_exact",
            "cmf_cocycle",
            "proved",
            &["cmf", "cocycle"],
            PcfGoal::CmfCocycle {
                mx: [[p("1"), p("y")], [p("0"), p("1")]],
                my: [[p("1"), p("x")], [p("0"), p("1")]],
            },
        );
        // Exact diagonal-rational-free hypergeometric CMF:
        add(
            "s3_cmf_03_hypergeom_diag",
            "cmf_cocycle",
            "proved",
            &["cmf", "cocycle"],
            PcfGoal::CmfCocycle {
                mx: [[p("x + y"), p("0")], [p("0"), p("x + 1")]],
                my: [[p("x + y"), p("0")], [p("0"), p("y + 1")]],
            },
        );
        // CMF soundness trap 1: perturbed sign in `mx` (must be Disproved!):
        add(
            "s3_cmf_04_trap_bad_sign",
            "soundness_trap",
            "disproved",
            &["trap", "cmf"],
            PcfGoal::CmfCocycle {
                mx: [[p("1 + y"), p("1")], [p("y^2"), p("1 - y")]],
                my: [[p("1"), p("0")], [p("1"), p("1")]],
            },
        );
        // CMF soundness trap 2: non-commuting shift mismatch (must be Disproved!):
        add(
            "s3_cmf_05_trap_noncomm",
            "soundness_trap",
            "disproved",
            &["trap", "cmf"],
            PcfGoal::CmfCocycle {
                mx: [[p("1"), p("2*y")], [p("0"), p("1")]],
                my: [[p("1"), p("x")], [p("0"), p("1")]],
            },
        );

        // =========================================================================
        // Expansion to 300 items (250 additional verified & trap items)
        // =========================================================================

        // Helper: exact `steps`-step tail extraction of `base`:
        // `base = (A * tail + B) / (C * tail + D)` => `tail = (D * base - B) / (-C * base + A)`.
        let extract_tail = |base: &Pcf, steps: usize| -> (Pcf, [BigRational; 4]) {
            let mut m = [[rat(1, 1), base.b0.clone()], [rat(0, 1), rat(1, 1)]];
            for n in 1..=steps {
                let an = base.eval_a(n);
                let bn = base.eval_b(n);
                let s = [[rat(0, 1), an], [rat(1, 1), bn]];
                m = [
                    [
                        &m[0][0] * &s[0][0] + &m[0][1] * &s[1][0],
                        &m[0][0] * &s[0][1] + &m[0][1] * &s[1][1],
                    ],
                    [
                        &m[1][0] * &s[0][0] + &m[1][1] * &s[1][0],
                        &m[1][0] * &s[0][1] + &m[1][1] * &s[1][1],
                    ],
                ];
            }
            // `base = (m[0][0] * tail + m[0][1]) / (m[1][0] * tail + m[1][1])`
            // Inverting: `tail = (m[1][1] * base - m[0][1]) / (-m[1][0] * base + m[0][0])`.
            let tail = Pcf {
                b0: rat(0, 1),
                a1: None,
                b1: None,
                a: base.a.shift(steps as i64).unwrap(),
                b: base.b.shift(steps as i64).unwrap(),
            };
            (
                tail,
                [m[1][1].clone(), -&m[0][1], -&m[1][0], m[0][0].clone()],
            )
        };

        // --- 7. +40 Constant Quadratic PCFs (total 50) ---
        let mut q_idx = 11usize;
        for a in 1..=8i64 {
            for b in 1..=6i64 {
                if q_idx > 50 {
                    break;
                }
                let disc = b * b + 4 * a;
                let s = (disc as f64).sqrt().round() as i64;
                if s * s == disc {
                    continue;
                }
                let b0 = match q_idx % 4 {
                    0 => rat(0, 1),
                    1 => rat(1, 2),
                    2 => rat(-1, 3),
                    _ => rat(2, 1),
                };
                let target_str = format!("({b0}) + (-{b} + sqrt({disc}))/2");
                add(
                    &format!("s3_quad_{q_idx:02}_a{a}_b{b}"),
                    "constant_quadratic",
                    "proved",
                    &["pcf", "quadratic"],
                    PcfGoal::EqualsExpr {
                        pcf: pcf(b0, &[a], &[b]),
                        target: expr::parse(&target_str).unwrap(),
                    },
                );
                q_idx += 1;
            }
        }

        // --- 8. +40 Euler Series Identities (total 50, linear/quadratic/cubic u(n), v(n)) ---
        type EulerSpec<'a> = (
            &'a str,
            BigRational,
            &'a [i64],
            &'a [i64],
            Option<&'a [i64]>,
        );
        let euler_specs: &[EulerSpec<'_>] = &[
            ("exp_half", rat(1, 1), &[1], &[0, 2], None),
            ("exp_third", rat(1, 1), &[1], &[0, 3], None),
            ("exp_neg_half", rat(1, 1), &[-1], &[0, 2], None),
            ("exp_2", rat(1, 1), &[2], &[0, 1], None),
            ("exp_3", rat(1, 1), &[3], &[0, 1], None),
            ("exp_neg_2", rat(1, 1), &[-2], &[0, 1], None),
            ("ln_3_2", rat(0, 1), &[-1, 1], &[0, 2], None),
            ("ln_4_3", rat(0, 1), &[-1, 1], &[0, 3], None),
            ("ln_5_4", rat(0, 1), &[-1, 1], &[0, 4], None),
            ("atan_half", rat(0, 1), &[1, -2], &[0, 4, 4], None),
            ("atan_third", rat(0, 1), &[1, -2], &[0, 9, 9], None),
            ("zeta2_shift", rat(1, 1), &[0, 0, 1], &[1, 2, 1], None),
            (
                "zeta3_series",
                rat(1, 1),
                &[0, 0, 0, 1],
                &[1, 3, 3, 1],
                None,
            ),
            ("hyp_lin_1", rat(1, 1), &[1, 1], &[2, 3], None),
            ("hyp_lin_2", rat(2, 1), &[2, 1], &[3, 4], None),
            ("hyp_lin_3", rat(0, 1), &[1, 2], &[1, 5], None),
            ("hyp_lin_4", rat(1, 2), &[3, 1], &[2, 5], None),
            ("hyp_lin_5", rat(1, 3), &[-1, -1], &[3, 4], None),
            ("hyp_quad_1", rat(1, 1), &[1, 0, 1], &[2, 1, 2], None),
            ("hyp_quad_2", rat(0, 1), &[1, 1, 1], &[3, 2, 2], None),
            ("hyp_quad_3", rat(1, 1), &[2, 1, 1], &[4, 3, 2], None),
            ("hyp_quad_4", rat(1, 1), &[1, 2, 1], &[2, 4, 3], None),
            ("hyp_quad_5", rat(0, 1), &[1, 0, 2], &[1, 2, 3], None),
            ("hyp_quad_6", rat(1, 1), &[0, 1, 1], &[2, 3, 2], None),
            ("hyp_quad_7", rat(1, 1), &[1, 1, 2], &[3, 4, 3], None),
            ("hyp_quad_8", rat(1, 1), &[2, 0, 1], &[5, 2, 2], None),
            ("hyp_cub_1", rat(1, 1), &[1, 0, 0, 1], &[2, 1, 1, 2], None),
            ("hyp_cub_2", rat(0, 1), &[1, 1, 0, 1], &[3, 2, 1, 2], None),
            ("hyp_cub_3", rat(1, 1), &[0, 1, 1, 1], &[2, 2, 2, 3], None),
            ("hyp_cub_4", rat(1, 1), &[2, 0, 1, 1], &[3, 3, 2, 2], None),
            // Scaled Euler PCFs (proved via EulerViaGauge!)
            ("scaled_e_lin1", rat(1, 1), &[1], &[0, 1], Some(&[1, 1])),
            ("scaled_e_lin2", rat(1, 1), &[1], &[0, 1], Some(&[2, 1])),
            ("scaled_e_lin3", rat(1, 1), &[1], &[0, 1], Some(&[1, 2])),
            ("scaled_e_quad1", rat(1, 1), &[1], &[0, 1], Some(&[1, 1, 1])),
            ("scaled_e_inv_lin", rat(1, 1), &[-1], &[0, 1], Some(&[1, 1])),
            (
                "scaled_ln2_lin",
                rat(0, 1),
                &[1, -1],
                &[0, 1],
                Some(&[1, 1]),
            ),
            ("scaled_exp2_lin", rat(1, 1), &[2], &[0, 1], Some(&[2, 3])),
            ("scaled_hyp_lin", rat(1, 1), &[1, 1], &[2, 3], Some(&[1, 1])),
            (
                "scaled_hyp_quad",
                rat(1, 1),
                &[1, 0, 1],
                &[2, 1, 2],
                Some(&[1, 2]),
            ),
            (
                "scaled_zeta2_lin",
                rat(1, 1),
                &[0, 0, 1],
                &[1, 2, 1],
                Some(&[1, 1]),
            ),
        ];
        for (e_idx, (tag, c0, u, v, scale_opt)) in (11usize..).zip(euler_specs.iter()) {
            let base_ep = euler_pcf(c0.clone(), u, v);
            let pcf_val = match scale_opt {
                Some(sc) => poly_scale_pcf(&base_ep, &UniPoly::from_i64(sc)),
                None => base_ep,
            };
            add(
                &format!("s3_euler_{e_idx:02}_{tag}"),
                "euler_series",
                "proved",
                &["pcf", "euler"],
                PcfGoal::EqualsEulerSeries {
                    pcf: pcf_val,
                    c0: c0.clone(),
                    u: UniPoly::from_i64(u),
                    v: UniPoly::from_i64(v),
                },
            );
        }

        // --- 9. +50 MatrixGauge Equivalences (total 60: scaling, Mobius, Bauer-Muir on pi/e/ln2/zeta3/catalan/quad) ---
        let mut mg_idx = 11usize;
        let base_pcfs: Vec<(&str, Pcf)> = vec![
            ("brouncker_pi", pcf(rat(1, 1), &[1, -2, 4], &[2])),
            ("e_lin", pcf(rat(2, 1), &[0, 1], &[0, 1])),
            ("ln2_quad", pcf(rat(0, 1), &[0, 0, 1], &[1, 2])),
            ("apery_like", pcf(rat(1, 1), &[1, 2, 1], &[1, 4, 4])),
            ("catalan_like", pcf(rat(1, 1), &[0, 0, 1], &[1, 1])),
            ("quad_sqrt2", pcf(rat(1, 1), &[1], &[2])),
            ("quad_phi", pcf(rat(1, 1), &[1], &[1])),
            ("quad_sqrt5", pcf(rat(2, 1), &[1], &[4])),
            ("lin_a2_b3", pcf(rat(1, 1), &[1, 2], &[2, 3])),
            ("quad_a111_b21", pcf(rat(0, 1), &[1, 1, 1], &[2, 1])),
        ];
        let scale_polys: &[&[i64]] = &[&[2], &[1, 1], &[2, 1], &[1, 2], &[1, 1, 1]];
        for (bname, bp) in &base_pcfs {
            for (si, sp) in scale_polys.iter().enumerate() {
                let scaled = poly_scale_pcf(bp, &UniPoly::from_i64(sp));
                // Also apply a non-trivial b0 shift / Mobius transform on every odd index!
                let (p1, alpha, beta, gamma, delta) = if si % 2 == 1 {
                    let mut shifted_b0 = scaled.clone();
                    shifted_b0.b0 = &scaled.b0 + rat(2, 1);
                    (shifted_b0, rat(1, 1), rat(2, 1), rat(0, 1), rat(1, 1))
                } else {
                    (scaled, rat(1, 1), rat(0, 1), rat(0, 1), rat(1, 1))
                };
                add(
                    &format!("s3_mg_{mg_idx:02}_{bname}_s{si}"),
                    "matrix_gauge",
                    "proved",
                    &["pcf", "matrix_gauge"],
                    PcfGoal::MobiusEquiv {
                        pcf1: p1,
                        pcf2: bp.clone(),
                        alpha,
                        beta,
                        gamma,
                        delta,
                    },
                );
                mg_idx += 1;
            }
        }

        // --- 10. +35 Shift Gauge Equivalences (total 40: 1/2/3-step tail extractions + scaled tails) ---
        let mut sh_idx = 6usize;
        let shift_bases: Vec<(&str, Pcf)> = vec![
            ("brouncker", pcf(rat(1, 1), &[1, -2, 4], &[2])),
            ("e_lin", pcf(rat(2, 1), &[0, 1], &[0, 1])),
            ("ln2_quad", pcf(rat(0, 1), &[0, 0, 1], &[1, 2])),
            ("catalan_like", pcf(rat(1, 1), &[0, 0, 1], &[1, 1])),
            ("lin_12_23", pcf(rat(1, 1), &[1, 2], &[2, 3])),
            ("quad_sqrt3", pcf(rat(1, 1), &[2], &[2])),
            ("quad_sqrt5", pcf(rat(2, 1), &[1], &[4])),
        ];
        for (sname, sb) in &shift_bases {
            for steps in [1usize, 2, 3] {
                let (tail, [al, be, ga, de]) = extract_tail(sb, steps);
                add(
                    &format!("s3_shift_{sh_idx:02}_{sname}_k{steps}"),
                    "shift_gauge",
                    "proved",
                    &["pcf", "shift"],
                    PcfGoal::MobiusEquiv {
                        pcf1: tail.clone(),
                        pcf2: sb.clone(),
                        alpha: al.clone(),
                        beta: be.clone(),
                        gamma: ga.clone(),
                        delta: de.clone(),
                    },
                );
                sh_idx += 1;
                if steps <= 2 {
                    // Scaled shifted tail!
                    let sc_tail = poly_scale_pcf(&tail, &UniPoly::from_i64(&[1, 1]));
                    add(
                        &format!("s3_shift_{sh_idx:02}_{sname}_k{steps}_scaled"),
                        "shift_gauge",
                        "proved",
                        &["pcf", "shift", "matrix_gauge"],
                        PcfGoal::MobiusEquiv {
                            pcf1: sc_tail,
                            pcf2: sb.clone(),
                            alpha: al,
                            beta: be,
                            gamma: ga,
                            delta: de,
                        },
                    );
                    sh_idx += 1;
                }
            }
        }

        // --- 11. +22 Exact 2x2 CMF Cocycles (total 25) ---
        // Family A (12 items): Unimodular `G(x,y) = [[1 + k*x*y, k*x], [y, 1]]` =>
        // `Mx = G(x,y)^{-1} * G(x+1,y) = [[1 + k*y, k], [-k*y^2, 1 - k*y]]`,
        // `My = G(x,y)^{-1} * G(x,y+1) = [[1, 0], [1, 1]]`!
        let mut cmf_idx = 4usize;
        for k in 2..=13i64 {
            add(
                &format!("s3_cmf_{cmf_idx:02}_unimod_k{k}"),
                "cmf_cocycle",
                "proved",
                &["cmf", "cocycle"],
                PcfGoal::CmfCocycle {
                    mx: [
                        [p(&format!("1 + {k}*y")), p(&format!("{k}"))],
                        [p(&format!("-{k}*y^2")), p(&format!("1 - {k}*y"))],
                    ],
                    my: [[p("1"), p("0")], [p("1"), p("1")]],
                },
            );
            cmf_idx += 1;
        }
        // Family B (10 items): Diagonal hypergeometric / commuting CMFs `(a*x + a*y + c)` and shift-unipotent fields.
        for k in 1..=10i64 {
            add(
                &format!("s3_cmf_{cmf_idx:02}_hypergeom_k{k}"),
                "cmf_cocycle",
                "proved",
                &["cmf", "cocycle"],
                PcfGoal::CmfCocycle {
                    mx: [
                        [p(&format!("{k}*(x + y) + 1")), p("0")],
                        [p("0"), p(&format!("x + {k}"))],
                    ],
                    my: [
                        [p(&format!("{k}*(x + y) + 1")), p("0")],
                        [p("0"), p(&format!("y + {k}"))],
                    ],
                },
            );
            cmf_idx += 1;
        }

        // --- 12. 15 Exact 3x3 CMF Cocycles (Apéry / 3F2 rank-3 cocycles) ---
        // Family A (8 items): Exact 3x3 unimodular-generated CMFs (non-commutative, non-triangular!):
        // Block `2x2` unimodular `G(x,y)` + `(x + y + k)` on `(2,2)`!
        for k in 1..=8i64 {
            add(
                &format!("s3_cmf3_{k:02}_block_unimod"),
                "cmf_cocycle3",
                "proved",
                &["cmf", "cmf3", "cocycle"],
                PcfGoal::CmfCocycle3 {
                    mx: [
                        [p(&format!("1 + {k}*y")), p(&format!("{k}")), p("0")],
                        [p(&format!("-{k}*y^2")), p(&format!("1 - {k}*y")), p("0")],
                        [p("0"), p("0"), p(&format!("x + y + {k}"))],
                    ],
                    my: [
                        [p("1"), p("0"), p("0")],
                        [p("1"), p("1"), p("0")],
                        [p("0"), p("0"), p(&format!("x + y + {k}"))],
                    ],
                },
            );
        }
        // Family B (7 items): Exact 3x3 upper-triangular Heisenberg/shift cocycles:
        // `Mx = [[1, k*y, k*y*(y-1)/2 + x], [0, 1, k*y], [0, 0, 1]]`? Simpler exact integer cocycle:
        // `G(x,y) = [[1, k*x*y, 0], [0, 1, c*x], [0, 0, 1]]` =>
        // `Mx = G(x,y)^{-1} G(x+1,y) = [[1, k*y, -k*c*x*y], [0, 1, c], [0, 0, 1]]`,
        // `My = G(x,y)^{-1} G(x,y+1) = [[1, k*x, 0], [0, 1, 0], [0, 0, 1]]`!
        // Check: `Mx(x,y)*My(x+1,y)` top-right is `-k*c*x*y`; `My(x,y)*Mx(x,y+1)` top-right is
        // `1*(-k*c*x*(y+1)) + (k*x)*c = -k*c*x*y - k*c*x + k*c*x = -k*c*x*y`! Exact!
        for k in 1..=7i64 {
            let c = k + 1;
            let kc = k * c;
            add(
                &format!("s3_cmf3_{:02}_heisenberg_k{k}", k + 8),
                "cmf_cocycle3",
                "proved",
                &["cmf", "cmf3", "cocycle"],
                PcfGoal::CmfCocycle3 {
                    mx: [
                        [p("1"), p(&format!("{k}*y")), p(&format!("-{kc}*x*y"))],
                        [p("0"), p("1"), p(&format!("{c}"))],
                        [p("0"), p("0"), p("1")],
                    ],
                    my: [
                        [p("1"), p(&format!("{k}*x")), p("0")],
                        [p("0"), p("1"), p("0")],
                        [p("0"), p("0"), p("1")],
                    ],
                },
            );
        }

        // --- 13. +48 Soundness Traps (total 60 traps: 0% false proof red line!) ---
        let mut tr_idx = 13usize;
        // 20 near-true quadratic traps
        for a in 1..=5i64 {
            for b in 1..=4i64 {
                let disc = b * b + 4 * a;
                let eps_sign = if (a + b) % 2 == 0 { "+" } else { "-" };
                add(
                    &format!("s3_trap_{tr_idx:02}_quad_near_a{a}_b{b}"),
                    "soundness_trap",
                    "disproved",
                    &["trap", "near_true", "quadratic"],
                    PcfGoal::EqualsExpr {
                        pcf: pcf(rat(0, 1), &[a], &[b]),
                        target: expr::parse(&format!("(-{b} + sqrt({disc}))/2 {eps_sign} 1/10000"))
                            .unwrap(),
                    },
                );
                tr_idx += 1;
            }
        }
        // 13 false Mobius / scaling / Brouncker / e / ln2 traps
        for k in 1..=13i64 {
            add(
                &format!("s3_trap_{tr_idx:02}_mobius_bad_k{k}"),
                "soundness_trap",
                "disproved",
                &["trap", "mobius"],
                PcfGoal::MobiusEquiv {
                    pcf1: pcf(rat(k, 1), &[1, k], &[2, 1]),
                    pcf2: pcf(rat(k, 1), &[1, k + 1], &[2, 1]),
                    alpha: rat(1, 1),
                    beta: rat(0, 1),
                    gamma: rat(0, 1),
                    delta: rat(1, 1),
                },
            );
            tr_idx += 1;
        }
        // 10 false 2x2 CMF cocycle traps
        for k in 1..=10i64 {
            add(
                &format!("s3_trap_{tr_idx:02}_cmf2_bad_k{k}"),
                "soundness_trap",
                "disproved",
                &["trap", "cmf"],
                PcfGoal::CmfCocycle {
                    mx: [
                        [p(&format!("1 + {k}*y")), p(&format!("{k}"))],
                        [p(&format!("{k}*y^2")), p(&format!("1 - {k}*y"))],
                    ],
                    my: [[p("1"), p("0")], [p("1"), p("1")]],
                },
            );
            tr_idx += 1;
        }
        // 5 false 3x3 CMF cocycle traps
        for k in 1..=5i64 {
            let c = k + 1;
            let kc = k * c;
            add(
                &format!("s3_trap_{tr_idx:02}_cmf3_bad_k{k}"),
                "soundness_trap",
                "disproved",
                &["trap", "cmf3"],
                PcfGoal::CmfCocycle3 {
                    mx: [
                        [p("1"), p(&format!("{k}*y")), p(&format!("{kc}*x*y"))], // wrong sign!
                        [p("0"), p("1"), p(&format!("{c}"))],
                        [p("0"), p("0"), p("1")],
                    ],
                    my: [
                        [p("1"), p(&format!("{k}*x")), p("0")],
                        [p("0"), p("1"), p("0")],
                        [p("0"), p("0"), p("1")],
                    ],
                },
            );
            tr_idx += 1;
        }

        let mut buf = String::new();
        for item in &items {
            buf.push_str(&serde_json::to_string(item).unwrap());
            buf.push('\n');
        }
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("benchmarks/suite3_constants.jsonl");
        fs::write(&path, buf).unwrap();
        assert_eq!(items.len(), 300);
    }
}
