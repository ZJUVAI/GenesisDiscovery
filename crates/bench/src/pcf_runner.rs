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
        assert_eq!(items.len(), 50);
    }
}
