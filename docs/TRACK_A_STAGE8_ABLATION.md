# Track A Stage 8.3b: Local Lemma Bank Upgrade and Equal-Budget 3-Way Ablation

## Scope and Configuration

- **Exporter**: `crates/discover/src/bin/local_lemma_export.rs` (zero `benchmarks/` references in `crates/discover/`).
- **Archive**: `results/stage8/local_lemmas.jsonl`.
- **Exported lemmas**: `2239` flat pure-L0 verified lemmas (`1-var=2022`, `2-var=212`, `3-var=5`, from `6544` candidates) in `7.63s`.
  - Independent verification: 100% checked by both `verify::verify_proof` and `verify::logic::Certificate::check`.
  - `LemmaBank::load_files` reload check: `entries=2239`, `local_orientations=2188`, `arity2_orientations=214`, `radical_lift_lemmas=862`.
  - New Stage 8.3b families exported:
    - `gauge_sqrt`: `8`
    - `gauge_sqrt_mx` (`m in {2, 3, 5, 6, 7, 10, 12, 15}`): `72`
    - `gauge_cbrt`: `4`
    - `gauge_rat_convex`: `14`
    - `const_rad_2var`: `14`
    - `const_rad_3var`: `5`
- **Integration tests**: `cargo test -p prover --test lemma_bank_local` — `13 passed, 0 failed`.
- **Benchmark runtime settings**:
  - `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32`
  - `target/release/bench run <suite> --threads 32 --timeout 15`
  - Arm 1 (Baseline): `GENESIS_LEMMAS` unset
  - Arm 2 (Whole-only): `GENESIS_LEMMAS=results/stage8/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=0`
  - Arm 3 (Whole+Local): `GENESIS_LEMMAS=results/stage8/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=1 GENESIS_LEMMAS_STATS=results/stage8/stats_<suite>.jsonl`

## Equal-Budget 3-Way Ablation Table (Suites 4–6)

| Suite | Arm | Total | Proved | Disproved | Unknown | False Proofs | Wall Time (s) | Offline Replay | `local_attempts` | `local_term_hits` | `local_hits` | Arm 3 vs Arm 1 Net |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Suite 4 (`suite4_olympiad.jsonl`) | Arm 1 (Baseline) | 800 | 634 | 2 | 164 | 0 | 41.64 | 636/636 | 0 | 0 | 0 | — |
| Suite 4 (`suite4_olympiad.jsonl`) | Arm 2 (Whole-only) | 800 | 631 | 2 | 167 | 0 | 47.47 | 633/633 | 0 | 0 | 0 | — |
| Suite 4 (`suite4_olympiad.jsonl`) | Arm 3 (Whole+Local) | 800 | 632 | 2 | 166 | 0 | 51.50 | 634/634 | 49 | 174 | 0 | -2 |
| Suite 5 (`suite5_research.jsonl`) | Arm 1 (Baseline) | 800 | 606 | 0 | 194 | 0 | 20.99 | 606/606 | 0 | 0 | 0 | — |
| Suite 5 (`suite5_research.jsonl`) | Arm 2 (Whole-only) | 800 | 606 | 0 | 194 | 0 | 19.42 | 606/606 | 0 | 0 | 0 | — |
| Suite 5 (`suite5_research.jsonl`) | Arm 3 (Whole+Local) | 800 | 606 | 0 | 194 | 0 | 18.96 | 606/606 | 48 | 287 | 0 | +0 |
| Suite 6 (`suite6_lips.jsonl`) | Arm 1 (Baseline) | 550 | 293 | 0 | 257 | 0 | 47.54 | 293/293 | 0 | 0 | 0 | — |
| Suite 6 (`suite6_lips.jsonl`) | Arm 2 (Whole-only) | 550 | 293 | 0 | 257 | 0 | 48.22 | 293/293 | 0 | 0 | 0 | — |
| Suite 6 (`suite6_lips.jsonl`) | Arm 3 (Whole+Local) | 550 | 294 | 0 | 256 | 0 | 50.92 | 294/294 | 98 | 263 | 1 | +1 |

## Observations

- **Soundness**: `0` false proofs across all 9 runs. Every saved `<suite>_solution.jsonl.gz` replayed `100%` offline via `target/release/bench replay`.
- **Suite 6 gain (+1)**: Arm 3 proved `567_neq_P63` (`9/(2*(a + b + c)) <= 1/sqrt(2*a^2 + a*b + b*c) + 1/sqrt(2*b^2 + b*c + c*a) + 1/sqrt(2*c^2 + c*a + a*b)`) via `LocalIndex` gauge-parametric matching (`local_hits=1`, `local_arity2_hits=1`, `term_hits=3`). Neither Arm 1 nor Arm 2 proved this item.
- **Suite 4 variance (-2)**: Both items lost relative to Arm 1 (`imo_steps_imo_1983_p6_lemmas_imo_1983_p6_5_4` and `imo_steps_imo_1983_p6_lemmas_imo_1983_p6_5_9`) also timed out in Arm 2 (Whole-only) at the 15s budget (`11.0s` and `13.5s` in Arm 1, `15.1s`–`15.5s` in Arms 2 and 3). Arm 3 proved `+1` more item than Arm 2 (`632` vs `631`).
- **Suite 5 neutrality (+0)**: All three arms proved `606/800` with `0` regressions and lower wall time in Arm 3 (`18.96s` vs `20.99s`).
