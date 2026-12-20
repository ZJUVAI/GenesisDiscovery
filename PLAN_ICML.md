# ICML Paper 1 Plan: Zero-Hallucination Neuro-Symbolic Inequality Proving

## 1. Positioning and Core Claims

- **Working Title**: *Zero-Hallucination Neuro-Symbolic Inequality Proving via Counterexample-Guided Small-Model RL over a Minimal L0 Kernel*
- **Target Venue and Timeline**: ICML main track, **4-week (28-day)** execution schedule.
- **Evaluation Scope**: Inequality proving on **Suite 2 / Suite 4 / Suite 5** (2,300 held-out problems), plus **Suite 0 / Suite 1** (400 problems) for soundness and algebraic regression checks. Suite 3 (constants/PCFs) is reserved for a separate paper.
- **Hard Red Lines**:
  1. **100% Pure-L0 Certificates**: Every AI action compiles to existing minimal L0 rules in [crates/verify/](file:///data/user/GenesisDiscovery/crates/verify). No new complex Olympiad axioms are added. **False proof rate must remain 0%.**
  2. **Zero Benchmark Leakage**: All training data comes from leak-free synthetic generation and self-play trajectories. Canonical AST hashing enforces **0% overlap** with `benchmarks/suite*.jsonl`.
  3. **Full Local Reproducibility**: Training and all baselines run on local open-weight models with zero external API dependencies.

### Core Contributions
1. **Millisecond L0 Interactive Environment with Exact Counterexample Feedback (`StepEnv`)**: Wraps the pure-Rust prover and verifier as a high-throughput JSON-RPC environment. When an AI action creates a false subgoal, `StepEnv` returns an exact rational counterexample in milliseconds for immediate pruning and policy self-correction (far richer than Lean 4's `tactic failed`).
2. **Small-Model SFT + Online GRPO with Neuro-Symbolic Search**: Trains a compact **2B open model** (`Qwen/Qwen3.5-2B`) via backward synthetic SFT and online GRPO against `StepEnv`, paired with counterexample-pruned Best-First Search. The AI selects high-level transformations while the Rust symbolic engine closes leaf subgoals.
3. **Strong Multi-Tier Competition and Research Results**: Pushes pass rates on IneqMath (Suite 2: 80.5% baseline), Olympiad (Suite 4: 60.0% baseline), and Research Papers (Suite 5: 49.6% baseline) above both the pure symbolic baseline and much larger local open LLMs (`Qwen4-35B-A3B`), with 0% false proofs.

---

## 2. Hardware, Software, and Model Selection (Measured Facts)

- **GPUs**: NVIDIA RTX PRO 6000 Blackwell Server Edition (**96 GB VRAM** each); **2 GPUs (192 GB total)** available for overnight training and inference.
- **CPU / RAM / Disk**: 128 cores (cap at <= 48 Rust threads), 251 GiB RAM, **6.4 TB** free on `/data`.
- **Installed Stack**: Rust `1.100.1`, PyTorch `2.14.0+cu130`, `transformers 5.20.2`, `vllm 0.33.0`, `ms-swift 4.6.0` (`/usr/local/bin/swift`), `trl 0.29.1`, `peft 0.20.0`, `accelerate 1.15.0`, `flash_attn 2.8.3`, `modelscope 1.40.3`.
- **Selected Open-Weight Models (ModelScope, stored in `/data/user/models/`)**:
  - **Primary Small Policy**: `Qwen/Qwen3.5-2B` (4.55 GB, already downloaded to `/data/user/models/Qwen3.5-2B`). Fallback pure-text model: `Qwen/Qwen3-1.7B` if `ms-swift` encounters any VL-architecture compatibility issue.
  - **Local Large Open Baselines (zero API cost, fits on 1x 96 GB GPU)**: `Qwen/Qwen4-35B-A3B` (MoE, 35B total / 3B active) and optionally `Qwen/Qwen3.5-27B`.
- **Training Framework**: `ms-swift 4.6.0` for both full-parameter SFT (`swift sft`) and online GRPO (`swift rlhf --rlhf_type grpo --use_vllm true`).

---

## 3. Architecture and Pure-L0 Action Space

```text
  [Qwen3.5-2B Policy + Best-First Search (Python / vLLM)]
             |  Structured JSON Action
             v
  [StepEnv: Rust JSON-RPC Worker Pool (crates/prover/src/step_env.rs)]
     |-- 1. Parse and validate action preconditions
     |-- 2. Generate subgoals
     |-- 3. Millisecond exact rational counterexample check -> if false: prune + return witness
     +-- 4. Fast deterministic leaf solver (SOS / Tangent / egglog / L1) -> L0 cert fragment
             |
             v  Bottom-up pure-L0 composition into a single ProofCert
  [Independent L0 Replay (crates/verify)] -> 100% verified (0% false proofs)
```

### Action Space (All Compilable to Pure L0)

| Action | Parameters | L0 Compilation Path | Symbolic Gap Addressed |
| :--- | :--- | :--- | :--- |
| `InsertBridge` | `{"expr": "M"}` | Pure-L0 transitivity (`AddNonNeg` + `PolyIdentity`) | Guessing intermediate bridge expressions $A \ge M \ge B$ |
| `AddLemma` | `{"lemma": "P >= Q"}` | Pure-L0 Cut rule inlining | Custom Cauchy-Schwarz, Holder, AM-GM, Tangent, and Schur bounds |
| `CaseSplit` | `{"expr": "E"}` | Native `CaseSplitCert` ($E \ge 0$ vs $-E \ge 0$) | Targeted WLOG ordering and boundary splits without factorial blowup |
| `Substitute` | `{"kind": "ravi\|buffalo\|rescale", ...}` | Inverse algebraic substitution replay in L0 | Triangle Ravi substitution, Buffalo Way shifts, and rescaling |
| `CallLeafSolver` | `{"max_sos_degree": k, "max_multistep_depth": d}` | `BaselineStrategy` leaf closure | Deciding when to stop decomposing and close the leaf |

---

## 4. Zero-Leakage Data Construction

### 4.1 Strict Split
- **Held-Out Test Suites (never used for training)**:
  - `Suite 0` (200, soundness red line) and `Suite 1` (200, algebraic identities)
  - `Suite 2` (1,300, IneqMath), `Suite 4` (500, Olympiad), `Suite 5` (500, Research Papers)
- **Validation Set**: 1,000 held-out synthetic multi-step problems (`Synth-Val`) for SFT/RL checkpoint selection.

### 4.2 Training Data Pipeline (Target: 40,000+ Trajectories)
1. **Backward Multi-Step Synthesis (`bench synth-data`)**: Start from random L0-proved base inequalities (SOS, AM-GM, Schur, tangent bounds) and apply 1-4 valid inverse transformations (substitutions, rational combining, radical wrapping, bridge chaining). Produces both hard synthetic problems and verified gold action sequences.
2. **Counterexample Self-Correction Pairs**: Perturb action parameters to produce false intermediate bridges or lemmas, run `StepEnv` to obtain exact rational counterexamples, and construct `(State, BadAction, Counterexample) -> CorrectedAction` trajectories.
3. **Canonical AST Leakage Gate**: Compute variable-normalized, homogenized AST hashes for all generated problems and reject any collision against `benchmarks/suite*.jsonl` (**0 overlap**).

---

## 5. Complete Baseline Matrix and Training Plan

### 5.1 Baselines (Table 1 — No Missing Controls)
1. **Pure Symbolic**: Deterministic `BaselineStrategy` (no AI).
2. **Heuristic / Random Search + `StepEnv`**: Same search budget without a learned policy (controls for search-tree expansion alone).
3. **Qwen3.5-2B Base + `StepEnv`**: Zero-shot/few-shot un-tuned small model with `StepEnv`.
4. **Qwen4-35B-A3B Direct**: Large local open model generating direct one-step proposals without tree search.
5. **Qwen4-35B-A3B + `StepEnv`**: Large local open model with the same `StepEnv` and Best-First Search budget.
6. **Ours (Qwen3.5-2B SFT + `StepEnv`)**: Full-parameter SFT via `ms-swift 4.6.0` (push SFT accuracy high before RL).
7. **Ours (Qwen3.5-2B SFT + GRPO + `StepEnv`)**: Online GRPO trained directly with `StepEnv` L0 + counterexample rewards (Phase 2).

### 5.2 Ablations (Table 2 and Figures)
- **Ablation A**: Remove rational counterexample witnesses (return only `failed` vs exact rational witness).
- **Ablation B**: Remove individual actions (`InsertBridge`, `AddLemma`, `CaseSplit`, `Substitute`).
- **Ablation C**: SFT-only vs SFT + GRPO.
- **Figure 1 (Test-Time Scaling)**: Pass rate vs search node budget $B \in \{1, 4, 16, 64\}$ (Ours 2B vs 35B Prompted).
- **Figure 2 (Latency and Soundness)**: P50/P95 latency and 100% independent `bench replay` audit.

---

## 6. Four-Week (28-Day) Schedule

| Week | Core Tasks | Exit Criteria |
| :--- | :--- | :--- |
| **Week 1 (Days 1-7)**<br>Environment & Data | 1. Wire `crates/prover/src/step_env.rs` into `bench step-env` (JSON-RPC stdio)<br>2. Implement `bench synth-data` (40k+ zero-leakage multi-step + counterexample traces)<br>3. Verify `Qwen3.5-2B` with `ms-swift 4.6.0` + `vllm 0.33.0` | `cargo fmt/clippy/test` green; `StepEnv` P50 < 20 ms; 40k+ traces 100% L0-checked and 0 overlap with Suite 0-5 |
| **Week 2 (Days 8-14)**<br>Max-Performance SFT & All Baselines | 1. Build `ai/step_client.py` and `ai/search.py` (counterexample-pruned Best-First Search)<br>2. Run full-parameter SFT on `Qwen3.5-2B` (2x 96 GB overnight) and tune until SFT peaks on `Synth-Val`<br>3. Download `Qwen4-35B-A3B` and run all 6 Phase-1 baselines on Suite 0/1/2/4/5 | Complete Phase-1 Table 1 with 0% false proofs; 100% `bench replay` on all new solutions |
| **Week 3 (Days 15-21)**<br>Online GRPO & Ablations | 1. Run 2-3 overnight online GRPO rounds via `ms-swift 4.6.0` with live `StepEnv` rewards<br>2. Run full ablations (counterexample removal, action removal, budget scaling $B=1..64$) | Final paper numbers locked (target: Suite 2 >= 88%, Suite 4 >= 72%, Suite 5 >= 62%, 0% false proofs) |
| **Week 4 (Days 22-28)**<br>Analysis & ICML Draft | 1. Failure taxonomy and multi-step case studies (including counterexample self-correction)<br>2. Generate architecture diagram, scaling plots, and training curves<br>3. Write 8-page ICML LaTeX paper, appendix, and reproducibility scripts | Submission-ready ICML PDF and clean artifact package |

---

## 7. Experiment Results Log (Updated After Each Run)

All results below are measured on local hardware with zero external APIs. Every proved solution archive was audited by `./target/release/bench replay` (**53/53 archives, 0 failures, 100% L0 verified, 0% false proofs**). Note: `Qwen/Qwen4-35B-A3B` (`qwen4_moe`) is not yet supported by `vllm 0.35.0` / `transformers 5.25.1`, so `Qwen/Qwen3.5-27B` (11 shards, single 96 GB GPU) served as the local large open-weight baseline.

### Table 1A: Minimal-L0 Core (`MinimalLeafStrategy`, Degree <= 4, No Heuristics)

| Method | Suite 0 Disproved (200) | Suite 1 (200) | Suite 2 (1,300) | Suite 4 (500) | Suite 5 (500) | Avg Search (S2/S4/S5) | False Proofs | Replay |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `MinimalLeafStrategy` (No Search) | 195/200 | 200 (100.0%) | 440 (33.8%) | 204 (40.8%) | 172 (34.4%) | — | **0%** | 100% |
| Heuristic Search + Minimal `StepEnv` | 15/200 | 200 (100.0%) | 473 (36.38%, +33) | 222 (44.4%, +18) | 180 (36.0%, +8) | 0.52s / 0.74s / 0.24s | **0%** | 100% |
| `Qwen3.5-27B` Direct (1-shot, No Search) | 146/200 | 200 (100.0%) | 441 (33.92%, +1) | 204 (40.8%, +0) | 172 (34.4%, +0) | 1.79s / 3.00s / 3.18s | **0%** | 100% |
| `Qwen3.5-2B` Base + Minimal `StepEnv` | 103/200 | 200 (100.0%) | 442 (34.00%, +2) | 210 (42.0%, +6) | 176 (35.2%, +4) | 2.39s / 4.24s / 4.82s | **0%** | 100% |
| `Qwen3.5-27B` + Minimal `StepEnv` | 187/200 | 200 (100.0%) | 453 (34.85%, +13) | 206 (41.2%, +2) | 174 (34.8%, +2) | 20.39s / 34.10s / 35.17s | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v2 + Minimal `StepEnv`)** | 6/200 | 200 (100.0%) | 452 (34.77%, +12) | 213 (42.6%, +9) | 175 (35.0%, +3) | 1.83s / 2.93s / 3.65s | **0%** | 100% |
| Ablation: `Qwen3.5-2B` SFT v2 (No CE) | 6/200 | 200 (100.0%) | 454 (34.92%, +14) | 210 (42.0%, +6) | 174 (34.8%, +2) | 1.76s / 2.73s / 3.49s | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v3 + Minimal `StepEnv`)** | 72/200 | 200 (100.0%) | 449 (34.54%, +9) | 218 (43.6%, +14) | 175 (35.0%, +3) | 3.64s / 5.65s / 6.52s | **0%** | 100% |
| Ablation: `Qwen3.5-2B` SFT v3 (No CE) | 7/200 | 200 (100.0%) | 447 (34.38%, +7) | 216 (43.2%, +12) | 174 (34.8%, +2) | 2.91s / 4.95s / 5.94s | **0%** | 100% |
| Heuristic Search (8-action) + Minimal `StepEnv` | — | — | 882 (67.85%, +442) | — | — | — | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v4, 8-act + v5 Wrap, Minimal)** | 73/200 | 200 (100.0%) | **587 (45.15%, +147)** | **239 (47.8%, +35)** | **225 (45.0%, +53)** | 6.59s / 6.04s / 7.86s | **0%** | 100% |

### Table 1B: Full Symbolic Engine (`BaselineStrategy` Leaf)

| Method | Suite 0 Disproved (200) | Suite 1 (200) | Suite 2 (1,300) | Suite 4 (500) | Suite 5 (500) | Avg Search (S2/S4/S5) | False Proofs | Replay |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pure Symbolic (`BaselineStrategy`) | 195/200 | 200 (100.0%) | 1,047 (80.54%) | 298 (59.6%)* | 248 (49.6%) | — | **0%** | 100% |
| Heuristic Search + Full `StepEnv` | 107/200 | 200 (100.0%) | 1,053 (81.00%, +6) | 302 (60.4%, +4) | 254 (50.8%, +6) | 10.10s / 14.29s / 2.79s | **0%** | 100% |
| `Qwen3.5-2B` Base + Full `StepEnv` | 112/200 | 200 (100.0%) | 1,049 (80.69%, +2) | 301 (60.2%, +3) | 248 (49.6%, +0) | 5.39s / 6.56s / 5.06s | **0%** | 100% |
| `Qwen3.5-27B` + Full `StepEnv` | 185/200 | 200 (100.0%) | 1,048 (80.62%, +1) | 298 (59.6%, +0) | 251 (50.2%, +3) | 31.02s / 38.83s / 38.17s | **0%** | 100% |
| `Qwen3.5-2B` SFT v1 + Full `StepEnv` | 7/200 | 200 (100.0%) | 1,047 (80.54%, +0) | 301 (60.2%, +3) | 249 (49.8%, +1) | 3.99s / 4.38s / 3.51s | **0%** | 100% |
| Ablation: `Qwen3.5-2B` SFT v1 (No CE) | 8/200 | 200 (100.0%) | 1,047 (80.54%, +0) | 301 (60.2%, +3) | 248 (49.6%, +0) | 3.88s / 3.83s / 3.87s | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v2 + Full `StepEnv`)** | 6/200 | 200 (100.0%) | 1,049 (80.69%, +2) | 301 (60.2%, +3) | 248 (49.6%, +0) | 4.83s / 5.01s / 4.06s | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v3 + Full `StepEnv`)** | 74/200 | 200 (100.0%) | 1,049 (80.69%, +2) | 302 (60.4%, +4) | 249 (49.8%, +1) | 8.12s / 8.05s / 7.48s | **0%** | 100% |
| **Ours (`Qwen3.5-2B` SFT v4, 8-act + v5 Wrap, Full)** | 71/200 | 200 (100.0%) | 1,049 (80.69%, +2) | **302 (60.4%, +4)** | **250 (50.0%, +2)** | 8.08s / 6.74s / 8.67s | **0%** | 100% |

*\*Note: `benchmarks/suite4_olympiad_solution.jsonl.gz` contains 298 proved + 2 disproved items (300 total verified records; `eval_all.py` counts proved items separately).*
