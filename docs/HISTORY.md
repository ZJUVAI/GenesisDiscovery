# GenesisDiscovery research history

[Current project goals and acceptance criteria](../PLAN.md) ·
[V9 study records](#v9-study-records) · [V9 timing results](#study-18-coefficient-cost)

This file preserves earlier measurements and decisions. Historical next
actions refer to the time of each experiment. Only PLAN.md sets current work.
The original records include English and Chinese text. Paths in command
examples start at the repository root.

## Project history through V8

GenesisDiscovery is a pure-Rust mathematical proving and symbolic discovery engine.
Only `verify` can accept mathematical evidence. False proof rate must remain 0%.

## 1. Architecture

| Crate | Responsibility |
| --- | --- |
| `expr` | Safe AST, parser (no `eval`), exact `BigRational`, rational intervals, sparse polynomials, CAD, scoped `Statement` and `Lower`. |
| `algebra` | Exact fields, isolated real roots, rational nullspace, polynomial division and matrices. |
| `proof` | Proof DAG builder (`ir::Builder`) and L0 `CertBuilder`. |
| `egraph` | Native `egglog` equality and partial-order saturation exporting L0 certificates. |
| `verify` | Pure-Rust trusted kernel (zero C deps). Profiles: `minimal_l0`, `scoped_logic`, `real_closed_field`, and `pcf`. |
| `prover` | Untrusted search engine (`engine`, `Theory`/`Registry`, SOS, `gram`, `StepEnv`). No dependency on `discover`. |
| `discover` | Leak-free symbolic discovery engine and `discovery` CLI. Zero access to `benchmarks/`. |
| `bench` | Parallel benchmark runner, scoreboard and independent replay CLI. No dependency on `discover`. |

## 2. Benchmark Validation (V6)

Release run: 40 workers, `OPENBLAS_NUM_THREADS=1`, cooperative 60 s timeout per item.

| Suite | Inputs | Proved | Disproved | Unknown |
| --- | ---: | ---: | ---: | ---: |
| 0 · Soundness | 300 | 0 | 295 | 5 |
| 1 · Algebraic identities | 300 | 300 | 0 | 0 |
| 2 · IneqMath | 1,850 | 1,375 | 0 | 475 |
| 3 · Constants and PCF | 400 | 320 | 80 | 0 |
| 4 · Olympiad | 800 | 634 | 2 | 164 |
| 5 · Research | 800 | 606 | 0 | 194 |
| 6 · LIPS and 567NEQ | 550 | 294 | 0 | 256 |
| **Total** | **5,000** | **3,529** | **377** | **1,094** |

- **Replay**: 3,906/3,906 records matched source statements and passed independent replay (3,193 L0, 16 sign partitions, 297 counterexamples, 400 PCF; **0 false proofs**).
- **Performance**: 440.641 s wall time, 2.65 GiB peak RSS, 63.208 s slowest item.

## 3. Symbolic Discovery Progress (P0–P5)

Discovery uses symbolic methods only (AI search is outside this plan). Every accepted record must pass `verify` replay. Novelty remains `unknown` until a P3 literature check.

### Completed stages

| Stage | Scope | Measured result |
| --- | --- | --- |
| **P0** | Unified claim/evidence model (`Formula`, `Equality`, `Optimum`, `Pcf`), append-only JSONL, atomic checkpoints, Landlock isolation, migration audit. | 192/193 legacy `library/` rows accepted (1 PCF quarantined), 284 replayed claims, 0 false proofs. |
| **P1** | Grammar generation, exact refutation, `LibraryTheory` retrieval, blind rediscovery on 4 domains. | Blindly recovered squared AM–GM, Cauchy–Schwarz (`(a^2+b^2)(c^2+d^2) >= (ac+bd)^2`), and simplex bound `3 >= ab+ac+bc`. |
| **P2** | AST alignment, exact rational fitting, adaptive probes, symbolic bound + attainment/nonattainment proofs. | Proved 4 fixed-dimension positive-sphere suprema (strict bound + arbitrary approximation, unattained) and 3 blind quadratic families (`5/5` held-out each). |
| **P4** | Exact equivalence classes (`classes.rs`), orbit reduction (`relations.rs`), 3-var simplex sparse search (`sparse/`), coordinate-order proofs (`order.rs`), moment refinement (`refine.rs`), premise/reduction review (`review.rs`). | Quartic orbit+class transport cut grid checks by 95.69% and CPU by 55%. Baseline sparse run (`p4-release`, 648 records): 249 proved, 352 disproved, 47 unknown, 69 off-center optima, 13 rational proved. Cubic moment refinement proved full 3-piece lower envelope for `P_3 - 3 - k*(P_2 - 3)`. |
| **P5** | Legacy cleanup + D1–D4 upgrades (below). | `discover` reduced 8,401 -> 5,313 lines; `p5-final` reached **255 proved (+6)**, **18 rational proved (+5)**, **77 off-center optima (+8)**, 0 false proofs. |

### P5 Details (Cleanup and D1–D4)

- [x] **Legacy cleanup**: Removed `l1.rs`, `parametric.rs`, `evo.rs`, legacy `generate.rs` adapters, and 4 legacy `bench` discovery subcommands; dropped `bench -> discover` dependency; kept `migration.rs` self-contained.
- [x] **D1 / D1.5 (Solver escalation & cone-local SOS)**: Added two-tier `sparse::check` (`Config.escalate`, default `true`) and cone-local SOS in `sparse/order.rs` via `prover::sos::prove_inequality_sos_no_homog` with L0 inlining.
- [x] **D2 (Complex certificate reuse)**: Extended `retrieve::instantiate` to recursively instantiate `CaseSplitCert` branches with target assumption remapping (tested in `tests/transfer.rs`).
- [x] **D3 (Domain generalization & review)**: Added quotient-rule `tangent` for rational terms, `width <= 4` support via `algebra::rational_nullspace_basis`, archive-internal proved-term tracking in `review::Reference`, and prefix-free `generalize::parameter_groups`.
- [x] **D4 (Deterministic batch parallelism)**: Added bounded `rayon` batch execution (`Run.workers`, capped at 48) in `engine::resume` with ordered journal commits (verified identical to serial in `tests/archive.rs`).

### P5 Experiment Comparison (`tools/discovery_p4.py`)

| Run | Proved | Disproved | Unknown | Rational proved | Off-center (`away`) | CPU (s) | False proofs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `p4-release` (baseline) | 249 | 352 | 47 | 13 | 69 | 86.99 | 0 |
| `d1-p4` (D1 escalation only) | 250 | 352 | 46 | 13 | 70 | 243.86 | 0 |
| `p5-final` (D1.5 + D2–D4) | **255** | 345 | 48 | **18** | **77** | 192.17 | **0** |

- **Mathematical note on `refine-4`**: The degree-4 moment refinement open branch (`P_4 - 3 - k*(P_2 - 3) >= 57/8 - 3k/2`) is mathematically false past $k = 27/2$ because the true edge minimizer moves continuously along $a = 0, b+c = 3$ (producing a curved quadratic envelope, not a piecewise-linear one). The verifier correctly refused to prove it.

## 4. P6 — Conic Screening and Prover Lemma Reuse

- [x] **P6.1 — Conic reduction & non-triviality screening (`sparse/review.rs`, `discovery screen`)**:
  - Implemented Lawson–Hanson active-set NNLS + exact rational nullspace solve + L0 `PolyIdentity` certification (`Reference::conic`) over elementary and symmetric simplex bases.
  - Audited all 255 proved findings in `results/discovery/p5-final`: **124 unique classes** (110 polynomial, 14 rational) -> **2** single-term `direct` reduced, **8** multi-term L0-certified `conic` reduced, **114 surviving non-conic candidates** (100 polynomial, 14 rational). Post-hoc normalized string overlap with all 4,220 non-PCF goals in `benchmarks/` is **0** (literature novelty remains `unknown`).
- [x] **P6.2 — Read-only `LemmaBank` in `prover` + benchmark ablation (`prover::lemma_bank`)**:
  - Added `crates/prover/src/lemma_bank.rs` (zero `prover -> discover` dependency, `OnceLock`-cached `GENESIS_LEMMAS`, independent `verify` replay on load and instantiation, supports `CaseSplitCert`, implements `Theory`).
  - Paired ablation (`threads=32`, `timeout=15 s`, 1,119 archive records from `p5-final` + `p4-audit`, 0 false proofs, 100% replay):
    - **Suite 6 (550 items)**: baseline 292 proved (P50 475 ms, 28 timeouts) vs +`LemmaBank` 287 proved (-5, P50 625 ms, 34 timeouts).
    - **Suite 4 (800 items)**: baseline 631 proved (P50 49 ms, 16 timeouts) vs +`LemmaBank` 627 proved (-4, P50 51 ms, 26 timeouts).
  - **Diagnosis**: Zero net gain and slight timeout regression because (1) `p5-final` lemmas are degree 5–6 inhomogeneous polynomials on `a+b+c=3`, whereas Suite 4/6 unknowns are dominated by radicals (`radical_not_sos`: 184) and homogeneous/rational cyclic forms, and (2) permutation scanning ran before fast tactics on every subgoal.

## 5. P7 — Strong-Engine-Boundary Compositional Discovery

- [x] **P7.1 — Strong-engine baseline audit (`discovery screen --baseline-timeout`)**:
  - Audited all 114 surviving `p5-final` candidates against `prover::BaselineStrategy` (2 s timeout): **114/114 proved by baseline (`beyond_baseline = 0`)**.
  - Raised `sparse` degree cap to `2..=10`, raised `order::prove_with_sos` cone-local SOS cap to degree 8, added `cyclic_denominators` and `baseline_filter`: across 196 additional proved 3-var simplex candidates (`frontier-v1`/`v2`), **196/196** were also proved by `BaselineStrategy` (`beyond_baseline = 0`) because `prover::buffalo` subsumes 3-var simplex cone expansion.
- [x] **P7.2 — $O(1)$ `LemmaBank` boundary fallback (`prover::lemma_bank`, `prover::search`)**:
  - Replaced per-subgoal permutation scan with permutation- and scale-invariant `PolySig` hash lookup and moved `lemma_bank::try_prove` to run after `THEORIES`.
  - Suite 6 re-check (`threads=32`, `timeout=15 s`): **293 proved** (+1 vs baseline 292, +6 vs naive P6.2 287), P50 latency **389 ms** (vs 625 ms naive), timeouts **15** (vs 34 naive), **0 false proofs**.
- [x] **P7.3 — Certificate-first compositional frontier discovery (`discover::compose`, `discovery compose`)**:
  - Synthesizes tight 1-variable rational and radical local bounds (`x > 0`), proves each in pure L0, composes them into 3–5 variable sum-simplex (`sum x_i = n`), product-simplex (`prod x_i = 1`), and mixed rational+radical inequalities by inline L0 proof composition, verifies every certificate independently through `verify`, and filters against `BaselineStrategy` (2 s timeout).
  - Controlled run (`results/discovery/compose-v1`): 134 univariate candidates -> **100** L0-verified univariate local lemmas -> **256** L0-verified multi-variable theorems -> **161** proved by baseline, **95 strictly `beyond_baseline` (37.1%)** (64 emitted: 33 `mixed_sum_n4`, 14 `mixed_sum_n3`, 10 `prod_n3`, 7 `sum_n4`, including 6 hybrid rational+radical theorems). Independent replay: **64/64** (`archive.jsonl`) and **100/100** (`local_lemmas.jsonl`), **0 false proofs**.

## 6. Remaining Open Work

- [ ] **Compositional local-lemma rewriting in `prover::lemma_bank`**: Apply discovered 1-variable L0 local bounds term-by-term to additive multi-variable goals (with inline L0 proof composition) and measure Suite 4/6 ablation gain.
- [ ] **P3 — Literature review and reporting**: Cross-check selected `p5-final` and `compose-v1` theorems against external literature with recorded dates and sources; keep novelty separate from proof status.
- [ ] **Curved parametric envelopes**: Extend `refine.rs` to fit and certify nonlinear (e.g., quadratic) lower envelopes when boundary minimizers move continuously with `k`.
- [ ] **V6 prover follow-ups**: Wire `prover::gram` into main SOS, remove redundant `Cells` serialization in `verify`, cache `Options::from_env()`, and address remaining degree 5–6 cyclic open cases.

## 7. Verification Commands

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=4
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release -p discover
cargo build --release -p discover --bin discovery
python3 -B tools/discovery_p4.py results/discovery/repeat-p5
```

## 8. V7 Ramanujan Reproduction — 常数多项式连分数自主发现

**状态：已完成首轮实现和实验，部分验收项仍开放。** 先复现 [Raayoni 等，Nature 590, 67–73 (2021)](https://doi.org/10.1038/s41586-021-03229-4) 的数值猜想生成方法，再优化 Rust 实现。目标为域内可行公式发现率 ≥90%，官方代表性套件端到端加速 ≥100×。本轮固定套件和小型留出集达到数值目标。适用范围和未完成项见第 9 节。V6 的给定命题回放成绩不能计入自主发现。

**来源与范围。** 固定[官方仓库](https://github.com/RamanujanMachine/RamanujanMachine)提交 `6f8198f578b961ff78c1e5fa61ee23c1f92813db`，下称 RM。[setup.py](https://github.com/RamanujanMachine/RamanujanMachine/blob/6f8198f578b961ff78c1e5fa61ee23c1f92813db/setup.py) 标记为 `ramanujan 0.0.1`。此快照未见根目录许可文件或包许可声明。使用外部检出目录，独立编写 Rust 代码。复制或再发布源码前须确认授权。该提交与论文发表时运行版本的对应关系待核实。

论文报告双向匹配和梯度下降两种方法。[官方结果目录](https://github.com/RamanujanMachine/RamanujanMachine/tree/6f8198f578b961ff78c1e5fa61ee23c1f92813db/scripts/paper_results)仅有下列三个枚举脚本。表中范围为构造参数，实际域还受生成器和过滤条件限制。左侧上限指 `lhs_search_limit`。

| 固定计时用例 | 官方分母 A 与分子 B | 左侧上限 | 枚举器 |
| --- | --- | ---: | --- |
| `e_results.py` | 两者均按一次配置，系数在 [−5,5]。脚本注释写二次 | 5 | `EfficientGCFEnumerator` |
| `pi_results.py` | A 一次，系数在 [−13,13]。B 二次，系数在 [−11,11] | 20 | `ParallelGCFEnumerator` |
| `zeta3_results.py` | `Zeta3Domain1`，A=(2n+1)(u n(n+1)+v)，u,v∈[−50,50]，B=w n⁶，w∈[−10,−1] | 20 | `EfficientGCFEnumerator` |

RM 的参考代码位于 `ramanujan/LHSHashTable.py`、`ramanujan/poly_domains/` 和 `ramanujan/enumerators/`。[constants.py](https://github.com/RamanujanMachine/RamanujanMachine/blob/6f8198f578b961ff78c1e5fa61ee23c1f92813db/ramanujan/constants.py) 配置初筛 32 项、10 位键、50 位工作精度，复筛 1000 项、比较 100 位、2000 位工作精度。逐阶段核查实际算术和索引。README 的约数不能代替实测配置。此快照未找到可运行的梯度下降入口。按[作者预印本第 4 节和附录 E](https://arxiv.org/pdf/1907.00205)重建该方法，并逐项核对期刊版。重建结果与官方脚本分报。

### V7.1 固定参考环境

- **任务** 在独立目录检出 RM。锁定 Python、依赖、系统和 CPU 配置。先运行原脚本，记录兼容问题。
- **产物** 版本清单、文件摘要、运行命令、缓存策略、原始输出和必要的兼容补丁说明。
- **验收** 第二个干净环境能重跑三例。逐项核对实际生成数量、过滤数量及结果。原版失败时保留失败记录，单列修改版，暂停相应官方速度结论。

### V7.2 统一数学表示

- **任务** 对常数 C 搜索 $F=b_0+a_1/(b_1+a_2/(b_2+\cdots))=(pC+q)/(rC+s)$。右侧为整数系数 Möbius 变换，要求 $ps-qr\ne0$ 且 $rC+s\ne0$。RM 的 A 对应本仓库分母 b，B 对应分子 a。默认 $b_0=A(0)$，从 n=1 取 $a_n=B(n), b_n=A(n)$。允许独立首项及 `a1/b1` 覆盖，逐项记录偏移和系数顺序。
- **产物** 整数多项式、变换矩阵、首项和索引的双向转换规范。对接 `crates/verify/src/pcf.rs` 的 `Pcf`、`UniPoly`。
- **验收** 三个域各抽取边界和内部样本。前 12 层逐项及有限收敛子用精确分数交叉核对。错位、符号反转、奇异变换和首项遗漏均有反例。

### V7.3 冻结分级搜索域

- **任务** 六个目标为 e、π、ln 2、ζ(2)、ζ(3)、Catalan 常数 G。D0 取 A、B 次数 ≤1，系数及变换元素绝对值 ≤2。D1 严格复刻表中三个域。D2 对六常数取 A 次数 ≤1、B 次数 ≤2，系数及变换元素绝对值 ≤6，含负分子。D3 分块扩展至三次分母、六次分子及独立首项。
- **产物** 分域清单，含端点、零首系数规则、结构约束、首项范围、预算、分片编号和枚举顺序。
- **验收** 运行前锁定清单及摘要。逐域核对笛卡尔积、去重和过滤后的基数。D3 只报告完成分片的覆盖率。

### V7.4 建立隔离的已知公式库

- **任务** 从原论文、补充材料和手册收集至少 30 个非等价已知公式，覆盖六常数。记录出处、公式编号、适用条件、原式、标准式和证明状态。另存论文猜想。
- **产物** 只供评分器读取的基准及负例。依据 [DLMF 4.25.4](https://dlmf.nist.gov/4.25.E4) 核对 $z=1$ 与 $z=i/3$。前者给出 π/4，误标 ln 2 作负例。后者由 $2\operatorname{atanh}(1/3)=\ln 2$ 得 D2 样例 $F=2/\ln 2$，$b_n=6n+3$，$a_n=-n^2$（n≥1），$b_0=3$。
- **验收** 两人或两条独立推导路径核准每条记录。盲搜进程无法读取基准、历史结果、证明模板和 `benchmarks/`。用拒读测试和访问日志验证隔离。

### V7.5 建立暴力对照

- **任务** D0 全量枚举左右两侧配对。用大整数正向递推和独立反向代入核对有限值。保留退化项、极点和未决记录。
- **产物** 无哈希、无启发式剪枝的参考表及逐阶段计数。
- **验收** 两种算法在共同有定义的截断点完全一致。用小域穷举结果检查后续每次优化的候选差集。

### V7.6 复现 MITM-RF

- **任务** 双向匹配法（MITM-RF）先对常数变换建表，再枚举连分数查表。跟踪键截断、负数、相邻桶、碰撞和一键多值。保留 RM 兼容模式及扩大误差区间的研究模式。
- **产物** Rust 标量参考实现设计及左右表、初筛、复筛、最终匹配的追踪记录。拟置于 `crates/discover/src/pcf/`。
- **验收** D0 研究模式与暴力对照逐类一致。D1 兼容模式与 RM 逐阶段比对，逐条解释差异。任何未解释漏报均阻止性能验收。

### V7.7 重建论文梯度下降

- **任务** 按 Descent & Repel 方法，以常数变换与截断值之差的绝对值为损失。在直线上初始化多点。交替执行原损失梯度下降与点间反平方排斥。最后交替最小化到最近整数格点的距离平方和原损失。取整后重新验算。
- **产物** 论文参数对照表、随机种子、轨迹、步长、排斥强度、停止条件及未公开参数的假设清单。
- **验收** 复查预印本图 4、图 5 和表 6 的设置。比较固定种子下有无排斥的成功率、重复率和求值次数。按预印本表 1 逐例报告 e、π 的恢复或失败。无官方 GD 计时基线时不计入 100×。

### V7.8 分层精度与异常处理

- **任务** 浮点仅用于搜索。研究模式按 32、64、128 项继续倍增，分别跟踪奇偶子列。用精确有理数及常数区间核对至少 100 位，预先指定的重点候选核对 500 位。提高工作精度并增加保护位，单独记录截断误差。
- **产物** 每个深度的残差区间、稳定位数和终止原因。单列 Brouncker 慢收敛、振荡、零分子截断、零分母、近极点、溢出、非有限值和超时。
- **验收** 独立复算连续三档深度的舍入值。跨舍入边界时增精或记未决。无尾界时只记有限值相符。慢收敛及资源耗尽不得判伪。

### V7.9 等价去重

- **任务** 变换矩阵除公共因子并统一符号。检查非零逐层缩放、有限前缀吸收和索引平移，保留首项与目标变换。对每个合并给出精确恒等式及定义域条件。
- **产物** 代表式、原始成员、可重放变换链和疑似等价清单。
- **验收** 等价变体归为一类。仅数值接近或前缀相同的反例保持分离。打乱输入次序后，代表式和类数不变。

### V7.10 盲搜与发现率

- **任务** 评分方在运行前冻结域内可行类集合 E。要求至少一种标准表示落在指定域，且独立参考计算能在固定深度和精度预算内复核。公开每个排除原因。封存搜索输出后才解封答案。
- **产物** 逐常数、逐域、逐算法的命中表、漏报、误报、未决及域外清单。
- **验收** 发现率为命中的 E 中不同类数除以 |E|，目标 ≥90%。分母为零时标为不可评估。超时仍计入原分母。另报全库覆盖率及论文各表的复现程度。

### V7.11 独立复核与证明

- **任务** 独立程序从原始系数重建收敛子，用另一种常数算法复核。逐式分别检查有限递推、分母非零、收敛及极限等值。尝试 `crates/prover/src/pcf.rs` 的 `solve_pcf`，由 `verify` 独立回放。
- **产物** 逐式证据表、证书、回放日志和未证义务。复用 `crates/bench/src/pcf_runner.rs` 的回放接口处理支持的命题。
- **验收** 每条记录仅有一个证据等级。数值相符记 `numeric`。完整命题通过可信核回放才记 `proved`。严格反证通过回放才记 `disproved`。篡改证书必须被拒绝，错误证明数为零。

### V7.12 剖析 Rust 参考实现

- **任务** 审计现有 `discover_pcfs` 的固定系数循环、六常数浮点近似与证明调用。以 `Pcf::adjacent_convergents` 作精确抽检。分别测量启动、建表、枚举、递推、查表、复核、去重和写盘。
- **产物** RM 与 Rust 标量版的火焰图、阶段墙钟、CPU 时间、峰值常驻内存、分配次数和缓存未命中率。
- **验收** 同一输入能复现热点排序。报告未归入阶段的耗时及测量开销。按端到端耗时占比确定优化次序。

### V7.13 批量递推与内存布局

- **任务** 按次数分批。用有限差分生成整数多项式值。按字段连续存储系数及前两层分子、分母。对两列同步使用 $X_n=b_nX_{n-1}+a_nX_{n-2}$。复用缓冲区，测试向量化和不同块长，溢出前转大整数。
- **产物** 标量与批量内核、内存预算和块长扫描表。
- **验收** 覆盖尾块、首项覆盖、负数及溢出边界。精确路径逐层一致。浮点误差区间须包含参考值。报告每秒候选数和每候选字节数。

### V7.14 查表与安全剪枝

- **任务** 比较紧凑哈希表和排序键数组。桶内存储全部变换编号。仅用精确退化条件或已证不相交的区间排除候选。误差跨桶时查全范围，界不明时回退。
- **产物** 每条剪枝规则的充分条件、命中计数、边界反例和关闭开关。
- **验收** D0 全量及 D1 固定分片逐条开关对照，新增漏报为零。另列 RM 固有过滤及启发式实验的损失，禁止用未验证剪枝取得主成绩。

### V7.15 确定性并行

- **任务** 复用 `discover::engine` 的分批和有序提交方式。按系数块分片，共享只读左表，线程本地收集命中，再稳定归并。限制 Rayon 至多 48 个工作线程，底层数学库单线程。
- **产物** 分片清单、检查点、恢复日志、负载分布和内存曲线。
- **验收** 单核、多核、任务乱序及中断恢复的标准化结果摘要一致。分片无重复、无遗漏。分别报告吞吐量和并行效率。

### V7.16 优化高精度复核

- **任务** 仅对可能命中的候选提升精度。缓存带误差界的常数区间，复用递推状态。比较大整数分子分母延迟约分与逐步有理数约分。保留兼容模式的工作精度和比较规则。
- **产物** 精度升级表、回退日志、100 位与 500 位的耗时和内存明细。
- **验收** 与全程高精度对照核对所有命中和固定拒绝样本。近极点与舍入边界不得误判。500 位扩展实验单报。

### V7.17 固定端到端计时协议

- **任务** 固定上表三个 D1 用例。双方同机、同物理核心集合、同线程上限、同域、同过滤语义、同深度、同工作及比较精度、同输出要求。分别测 1 核与固定 8 核。主指标取 1 核。每例独立进程，清空应用缓存，从启动计至建表、搜索、复核、归并和结果写盘完成。双方使用相同的外部归一化步骤并计时。
- **产物** 环境、绑核、频率策略、内存上限、超时、依赖锁、编译选项和逐次墙钟日志。各预热一次，随后交替顺序配对测量至少 5 轮。热缓存另报。
- **验收** 每轮先核对域摘要、原始命中及等价类差集。每方每轮总时间为三例墙钟之和。总加速为 RM 各轮总时间中位数除以 Rust 各轮总时间中位数。目标 ≥100×。逐例列中位数、离散度、单核和多核结果。内核加速单列。任何缺例、失败、超时或结果不等价均须披露，不能据此宣称达标。禁止缩域、减精度或省略阶段。

### V7.18 消融与同预算质量比较

- **任务** 逐项关闭批处理、紧凑布局、剪枝、并行和分层精度，再测组合效果。另设等墙钟、等核数、等内存的扩展盲搜，比较 MITM-RF、GD 和混合策略。
- **产物** 时间、内存、漏报、误报及失败矩阵。列出非等价类数、达到 100 位的最小实测深度、次数、非零系数数和系数编码位数。
- **验收** 各项收益可追溯到原始运行。按常数列出更快或更简洁的候选及退化项。无尾界时注明深度是经验值。同预算产量不得折算为同结果加速。

### V7.19 文献查重与可复现实验

- **任务** 对候选的原式、倒数、平移和缩放形式检索论文、DLMF、作者后续工作及已发表证明。记录检索日期、查询式、出处、页码和对应变换。
- **产物** 文献对照表及拟置于 `results/discovery/v7/` 的实验包。含版本、命令、种子、域摘要、原始 JSONL、失败日志、评分器和证书索引。
- **验收** 独立人员从干净环境复跑，核对类集合、分母、证据等级和计时统计。文献状态与证明等级分列。未找到出处时保留“未查明”，不得宣称首次发现。

### V7.20 总验收与 V8 交接

- **任务** 按六常数汇总官方复现、重建实验和扩展搜索。逐项核对发现率、速度、质量、证明覆盖及失败原因。
- **产物** 验收表、可复跑命令、逐式证据索引和 V8 待办。向 V8 提交未解等值、慢收敛尾界、参数族推广和证书缺口，保留隔离的留出集。
- **验收** 每项标明达标、未达标或不可评估，并链接原始记录。独立重算 ≥90% 与 ≥100× 两项指标。缺少证据时保持未完成状态。V8 只能把通过回放的完整命题作为已证引理。

## 9. V7 首轮实验记录（2026-12-30）

[运行说明](../tools/v7/README.md)给出命令、版本和搜索域。[逐式证明索引](../tools/v7/PROOFS.md)列出推导、矩阵变换和文献。以下相对路径以本机 `results/discovery/v7/` 为根目录。该目录不纳入 Git。

| 里程碑 | 实测证据与验收边界 |
| --- | --- |
| V7.1 | 两个 Python 3.10.14 环境均跑通官方三个原脚本。保留 `initial-*.log` 的 SymPy 接口失败和 `original-*.log` 的依赖缺失。以 `one/` 和 `eight/` 记录成功运行。 |
| V7.2 | `v7` 测试核对三域前 12 层、倒推、首项覆盖及错误标签。对外记录用降幂顺序。可信核使用升幂顺序。 |
| V7.3 | D0、D1、D2、二次与三次结构域、宽域和因式域均有运行记录。另用 D0 尾式枚举独立首项，每个常数 45,000 个组合，440 个截断极点。8 条折回公式均已出现。 |
| V7.4 | `library.jsonl` 有 32 个按标准尾式区分的样例，含自行推导的族成员。它们可用于回归。按更强矩阵等价关系计数的 30 条独立文献基准仍待补足。每个隔离进程均有 Landlock 拒读日志。 |
| V7.5 | D0 对每个常数暴力检查 100,800 对。六个目标与查表结果完全一致。 |
| V7.6 | 三例分别命中 20、46、8 条，逐条匹配官方原始结果。官方 Bloom 初筛有 34、10,045、304 条，Rust 精确键匹配有 20、73、12 对。保留官方 π 分块迭代漏过的两个系数位置，以复刻实跑域。 |
| V7.7 | 图 4 的 600 点未命中。图 5 的 500 点在排斥强度 0.5 时恢复 e，关闭排斥时失败。表 1 的补充 π 搜索两种设置均成功。参数试验和轨迹见 `gd-*/`、`final/gd-*/`。 |
| V7.8 | 全部 63 个标准尾式均在独立计算中达到 100 位和 500 位。可信核对每个尾式给出精确区间。负例和慢收敛见 `controls.log`。 |
| V7.9 | 505 条含对照和重复运行的记录归成 63 个标准尾式。442 个归并证书通过回放。进一步核对 181 个矩阵链接和 19 个证明链接，两表有重叠。已查到的链接归成 17 组。其他等价关系仍可能存在。 |
| V7.10 | 试跑后建立的回归库命中 10/10 个直接可行样例，全库 10/32。独立因式域在首次运行前冻结 8 个可行文献尾式，命中 8/8，漏报 0。按矩阵归组为 2/2。该小样本不能估计任意域的发现率。 |
| V7.11 | `tails.jsonl` 有 63 个可复查尾界，均与目标在 500 位舍入上相符。63 个等值命题均有书面论证或对应文献。可信核仅回放了收敛区间和矩阵关系。完整等值仍标为 `numeric`，本轮新增完整 `proved` 为 0。 |
| V7.12 | 已记录分阶段耗时、墙钟、CPU 时间和峰值内存。当前环境缺少 perf，未取得火焰图、硬件缓存计数和分配次数。 |
| V7.13 | 实现 64 路批量递推和预计算系数。后续版本把深层多项式求值改为 i128，以容纳扩展六次项。原计时域的 12 个 ζ(3) 复核对只用 −1 或 −4，未触发该溢出。有限差分路径 0.588 s。8、32、64、128 路分别为 0.653、0.641、0.657、0.610 s。详见 `sweep.jsonl`。 |
| V7.14 | 浮点误差界不明确时回退到整数，单独复刻官方 π 浮点路径。D0 无新增漏报。全域慢收敛漏报率未知。同轮排序键 0.909 s，紧凑表 0.657 s。 |
| V7.15 | 单核、四核及八核 D1 输出相同。按用例保存摘要，支持用例间恢复。π 用例分四片，在两片后中断并恢复。14、11、12、9 条命中归并后与未分片输出逐字节一致。 |
| V7.16 | 使用大整数递推、区间常数及延迟除法。独立复核使用反向递推及 630 位工作精度。三例在 32、64、128、256 层逐层约分与延迟约分完全相同。单次耗时见 `reduction.log`，不计入主成绩。 |
| V7.17 | 固定三例同机同核、每例冷应用缓存、预热 1 轮后交替运行 5 轮。单核总墙钟中位数 77.060 s / 0.576 s = **133.79×**。八核 78.990 s / 0.259 s = **305.11×**。每轮输出相同，漏报、额外匹配和超时均为 0。官方保留默认 Unicode 打印。两方均计入公共 JSONL 归一化。计时版本见 `timed-source/`，后续构建另测。 |
| V7.18 | 后续构建单核三轮消融中位数为默认 0.727 s、标量 0.654 s、整数键 1.071 s。批量路径未优于标量。另按单核 77.059 s 上限，仅比较 e、π、ζ(3)。官方第 3 轮 75.941 s 得 7 组，扩展运行 35.120 s 得 8 组。新增第 61 组为已知 ζ(3) 公式。e 最佳深度 29→27，系数位数 11→21，源于前缀平移。π 和 ζ(3) 最佳深度仍为 128 和 32。三个目标的最小系数位数均未降低。 |
| V7.19 | `report-final.json`、`final/classes.json`、`links-final.jsonl`、`holdout-freeze.sha256` 和运行说明提供复算依据。未认定任何公式首次发现。尚无第三方独立复跑记录。 |
| V7.20 | V8 继续处理完整解析等值回放、更多独立文献组、慢收敛尾界和未完成的性能对照。只允许完整命题回放成功后进入已证引理库。V7 暂不作全部验收通过声明。 |

工作区发布版测试为 185 项通过、0 项失败、1 项原有忽略。新增 Rust 目标与可信核通过针对性 Clippy 检查。原始输出见 `workspace-final.log`、`test-latest.log` 和 `regression.log`。

## 10. V7 等值回放与补充实验（2026-12-30）

[独立回放说明及引理证明](../tools/v7/replay/README.md)给出命令和可信边界。以下路径以
`results/discovery/v7-replay/` 为根。原始 `v7/` 与第 9 节保留首轮口径。

| 项目 | 复核结论与证据 |
| --- | --- |
| V7.1 | 保留官方固定版本、依赖和各轮日志。另用官方 e 脚本采样。 |
| V7.2 | 降幂输入与外部命题绑定。拒绝错误常数、极限、退化矩阵、极点和伪造传递。 |
| V7.3 | 新增六次分子域和大斜率域。见 `stretch/config.json` 与各域日志。 |
| V7.4 | `catalog.jsonl` 含六常数 35 组。其中 30 组来自同一手册公式。指数速率区分这 30 组。另 5 组分属其余目标。 |
| V7.5 | 保留六目标 D0 暴力对照。新增域未做完整暴力对照。 |
| V7.6 | 本轮同预算实验的原 12 份命中表与上轮逐字节相同。D1 保留 74 条。 |
| V7.7 | 沿用原始轨迹。图 4 的 π 未命中。表 1 补充域的结果单列。 |
| V7.8 | 30 组对数参数以 155 位工作精度倒推。100 位检查全通过。最深 2,359,368 层。原 63 类保留 500 位记录。 |
| V7.9 | 17 个起点和 46 条矩阵边覆盖 63 类。每条边要求两端收敛。无起点的环无法通过等值验收。 |
| V7.10 | `grid/` 冻结 2 个对照和 28 个留出参数。搜索 342,132 对互素系数，命中 28/28 和 2/2。全库 30/35。初跑为空目录隔离。后续 Landlock 拒读复跑输出一致。该域依据文献结构设计。初始预算未设数值深度，独立倒推属后验检查。 |
| V7.11 | `complete/replayed.jsonl` 的 63 项均通过 PCF 分析规则。新增 28 个参数也通过。规则依赖书面证明的积分、级数、微分方程和极限引理。L0 未扩充。尚无第三方审计。原冻结验证器拒绝 27 条，保留 `grid/initial-failure.jsonl`。增加带截距的归纳下界后对原数据复验通过。 |
| V7.12 | `profiles/` 含官方 Python、Rust 标量和原计时程序火焰图。记录模拟缓存和分配数。硬件计数器与 task-clock 权限被拒。每例有 288 字节可能丢失。完整分阶段计时仍有缺项。 |
| V7.13 | 保留批量、标量和不同通道数消融。未宣称批量一定更快。 |
| V7.14 | 新增对数搜索用浮点提出指数，再验整数关系与完整证书。未据此推断全域漏报率。 |
| V7.15 | 保留原单核、多核和分片恢复记录。补充质量实验固定单核。 |
| V7.16 | `grid/decimal.jsonl` 独立检查慢收敛参数。未解决所有慢收敛族。 |
| V7.17 | 历史固定版本 133.79× 和 305.11× 保持原口径。新增证明与剖析未纳入原计时。 |
| V7.18 | 同核同目标上限 77.059 s。新增六次域共 36.843 s。再加大斜率域从零跑共 42.205 s。两次均为 8 组，官方为 7 组。新增搜索未改善最佳深度或复杂度。 |
| V7.19 | `portable.tar.gz` 提供原始证据、源码、离线 Rust 依赖、重跑脚本和核验清单。外部官方仓库按固定版本单独获取。未主张文献首创。 |
| V7.20 | 保留硬件计数器、真正更快且非等价的公式、第三方审计和分析引理进一步形式化等开放任务。 |

## 11. V7 独立审计后的修复记录（2026-12-30）

[审计回应与运行步骤](../tools/v7/revision/README.md)和[分析引理证明](../tools/v7/revision/ANALYSIS.md)给出细节。
证据根目录为 `results/discovery/v7-audit/`。原审计见 `audit/AUDIT.md`。
第 9、10 节保留当时的记录。下表按审计项目补充。

| 项目 | 修复、证据和未决事项 |
| --- | --- |
| V7.1 | 核对固定官方版本。沿用原环境。两次新增官方原脚本限额测试均在 ζ(3) 完成前超时。保留 `official/` 与 `official-repeat/`。 |
| V7.2 | 新增独立首项回放接口。核对初始矩阵、分母区间、错误首项及极限。默认命题格式保持兼容。 |
| V7.3 | 新增匿名目标三种次数域和中央二项式级数域。冻结输入、代码与预算。旧域沿用旧证据。 |
| V7.4 | 旧对数网格归为已知族回归。新测试隐藏常数名和变换。六个进程均拒读答案、源码和历史结果。 |
| V7.5 | 保留 D0 过滤前后 625、450 对的边界。新增 D1 全量整数键对照与深层反向检查。 |
| V7.6 | 使用官方内存表适配器补全 π 的两个系数位置。双方逐字节核对各域系数、2,593,104 条变换键、105 对候选和 74 条命中。见 `domain.log`。 |
| V7.7 | 图 4 仍未命中。新增 ζ(3) 三次域梯度模型命中已知第 62 组。该试验单列。 |
| V7.8 | `accuracy.jsonl` 核对 50 位目标区间两端，另对全部 105 对用 4000 位上下文反向核验。相对误差和正确舍入分报。 |
| V7.9 | 新增两条 π 公式。指数不变量 1/4 和 1/64 区分它们及原 π 两组。一般矩阵分类仍无完备性证明。 |
| V7.10 | 冻结 19 条跨六常数参考式，以 600 位匿名小数搜索。19/19 命中并回放。原始 110 条均过有限深度复核。其余 91 条不计为新发现。已知族测试不推断未知族发现率。 |
| V7.11 | 评分与回放拒绝空批、重复、缺失、错标及未证结果。23 个子进程用例见 `negative.log`。新增二次代数变换、微分方程与欧拉级数的分析规则。书面引理未全部降至 L0。 |
| V7.12 | 沿用既有模拟剖析。新记录含各进程墙钟、CPU、峰值内存和阶段耗时。硬件计数器权限仍受限。 |
| V7.13 | 五步分块、32 通道转置和短整数矩阵回退。新增尾块及全域桶键核验。 |
| V7.14 | 修复 π 分支绕过 V7_EXACT 的问题。对照关闭位过滤器、改用排序索引和全整数键。 |
| V7.15 | 两组计时分别限 CPU 12 和 20–27。每例均核对归并输出。旧分片恢复记录保留。未系统测乱序负载。 |
| V7.16 | 复核全部 31 对未通过的深层候选。独立记录 π 两种公式的中间整数位数和反向定精度成本。 |
| V7.17 | 固定官方内存表适配器与 Rust 各预热一次，再交替五轮。均含归并和写盘。单核中位 55.479594 / 0.449987 s，123.29×。八核上限 57.917590 / 0.243422 s，237.93×。原始 Bloom 脚本另计。 |
| V7.18 | 八种配置共 96 个消融用例。相同 4 GiB、单核、77.059 s 上限下，适配基准 7 组，梯度 2 组，扩域查表 8 组，混合 10 组。第 61 组 ζ(3) 深度 166，未优于 32。 |
| V7.19 | 混合策略的 π 快式来自已知级数。深度从 128/651 降至 53/275，编码从 20 增至 232 位。前向整数求值均较慢。固定精度反向求值分别快 1.63× 和 2.20×。未主张文献首创。 |
| V7.20 | 新包 `portable.tar.gz` 包括拒绝测试、原始数据、冻结源码、重搜与离线回放。未完成项包括全部分析引理的底层形式化、任意域等价分类、图 4 恢复、硬件计数和独立新族验证。 |

## 12. V7 梯度实验与原脚本复核（2026-12-30）

[参数、来源与重跑步骤](../tools/v7/figure/README.md)及[表 1 两式的解析推导](../tools/v7/figure/PROOFS.md)补充第 11 节。数据位于 `results/discovery/v7-figure/`。

| 项目 | 实测和限制 |
|---|---|
| V7.1、V7.2、V7.17 | 原样运行固定版本三个脚本。单核、4 GiB、每轮上限 180 秒。三轮为 79.118、81.015、75.975 秒。各轮报告 20、46、8 条。旧限额 77.059 秒低于前两轮耗时。旧包装器本次在 76.039 秒完成。历史超时最后一条指令未知。与第 11 节严格适配器分列。 |
| V7.5、V7.7 | 预印本附录 E 和 Nature 补充材料 E 均说明图 4 只演示优化过程。原参数 1,681 点穷举未达数值阈值。按期刊首幅图推断分母索引加一、纵轴翻转后，绿色通道与损失的秩相关从 −0.078 变为 −0.993。推断版也未命中。保留两版出图和轨迹。 |
| V7.7、V7.8 | 独立前向差分检查 1,040 个偏导。图 5 主试验仅种子 29 命中，均匀起点漏报。事后扫描排斥强度时，均匀起点在 0.0005 和 0.1 命中。表 1 另设统一域。冻结隔离后 π、e 各命中 5/5。去掉排斥分别为 1/5、0/5。去掉格点下降均为 5/5。全部 25,914 点有逐点状态。 |
| V7.11、V7.18、V7.20 | 两式另给积分和收敛子误差推导，数值评分维持 `numeric`。新包 `portable.tar.gz` 沿用旧验收并重算两版梯度及穷举。原始步长和逐点轨迹仍未知。硬件计数器权限、底层分析形式化、一般等价分类及独立新族验证仍待解决。 |

## 13. V7 原始验收复审（2026-12-30）

[交接与复跑](../tools/v7/final/README.md)和[逐组文献核对](../tools/v7/final/SOURCES.md)对应新目录 `results/discovery/v7-final/`。下表使用解包路径。旧计时和旧失败保留。每轮新摘要来自运行中的实际输入。

| 项目 | 任务、交付与原始验收 |
|---|---|
| V7.1 | 达标。固定版本、第二环境与原样三例见 `figure/official.log`、`final/REAUDIT.md`。适配器单列。 |
| V7.2 | 达标。三域 12 层交叉核验与负例见 `crates/discover/src/bin/v7/main.rs` 测试。独立首项用 prefix 与验证 API。 |
| V7.3 | 新有限域达标。开跑前冻结 `final/controls/freeze.json` 与二进制。D0、D2、D3、首项分别为 625→450、371293→337324、1092420→937440、62500→45000。旧记录缺失的预冻结时间不可追补。见 `final/analysis.json`。 |
| V7.4 | 限定达标。六常数 35 式来自 3 份资料的 5 个定位，其中 30 式同族。双路径与拒读见 `final/library.json`、`revision/anonymous/*/run.log`。 |
| V7.5 | 达标。正反对照、20 极点和每目标 100800 对见 `revision/audit/d0.py` 和 `final/controls/brute-*`。关联摘要见 `analysis.json`。 |
| V7.6 | 适配域达标。每轮实际轴、全部有符号键和矩阵、105 对和 74 条逐项一致。原版 π 的 628 对差异单列。 |
| V7.7 | 达标。沿用 `figure/metrics.jsonl`、负结果与参数表。图 4 原文无成功要求。 |
| V7.8 | 达标。匿名 110 条及十组代表做正反递推与奇偶舍入。500 位第 4 号初次未决，扩至 8192 层后全部连续三档稳定。见 `final/depth-*.jsonl`。 |
| V7.9 | 固定集合达标。505 行五次打乱仍得同一 63 个代表。同首项不同尾式负例分离。见 `final/recovery-all/report.json`。 |
| V7.10 | 达标。冻结匿名域 e、π、ln 2、ζ(2)、ζ(3)、G 分别 3/3、2/2、6/6、4/4、3/3、1/1。合计 19/19。另列同族库 30/35。 |
| V7.11 | 十组达标。每组一个实际命中有 `final/ten/` 证书及 `verified.jsonl`。依赖人审分析引理。其余匿名行维持数值等级。 |
| V7.12 | 固定任务达标。阶段、未归入时间和测量开销见 `final/profiles.jsonl`、`analysis.json`。分配与模拟缓存见 `replay/profiles/main/`。硬件事件被拒。 |
| V7.13 | 达标。新边界测试、逐候选字节、吞吐与分块记录见 `strict.rs`、`final/analysis.json`。 |
| V7.14 | 达标。D0 适用开关与暴力全配对一致，D1 三个有命中分片逐项一致。见 `final/controls/` 和 `shards/`。 |
| V7.15 | 达标。11 个分片、真实中断、两片续用、长尾乱序、损坏拒绝及内存曲线见 `final/recovery-all/`。八核端到端效率 23.16%。 |
| V7.16 | 达标。105 对含 31 个拒绝，见 `revision/accuracy.jsonl`。100、500 位耗时与累计峰值内存分列。 |
| V7.17 | 适配合同达标。预热后五轮，单核 57.400014/0.508338 秒，112.92×。八核上限 58.274657/0.274390 秒，212.38×。逐轮域与结果差集为空。见 `final/{one,eight}/`、`recount.json`。 |
| V7.18 | 达标。96 个有效对照，提前全算 π 域 3619164 对，46 条命中不变。目录冲突与无命中试片单列。等预算基准 7 组、梯度 2 组、扩域 8 组、混合 10 组。π 定精度反向更快，正向更慢。ζ(3) 新增组 166 层慢于 32 层。 |
| V7.19 | 逐式查询与实际命中索引见 `final/ten-index.json`。前八式有文献，后两式已知级数的具体 PCF 先例未查明。第三方已独立复跑前包。此次新包的第三方复跑待办。 |
| V7.20 | `final/recount.json` 独立重算两指标。V8 仅导入回放通过的完整命题。保留匿名未证行、慢收敛尾界、参数推广和隔离留出集。新包第三方签收前不宣称全部验收结束。 |

### 14. V7 receipt amendment

The release map in `tools/v7/receipt/README.md` and the generated files in
`results/discovery/v7-receipt/` supersede the incomplete records in section 13.
Keep the earlier observations. The 19 sealed hits satisfy the fixed recall
gate. Historical D3 missed one Catalan reference. The original pi iterator
skips 628 surviving pairs. Only the matched adapter supports the reported
speed ratios. The two remaining pi formulas appear in the 2025 proceedings.
All ten proof groups have prior publications. The V8 import boundary and
the requirement for independent review remain in force.

### 15. Automatic series template discovery

- Goal. Generate series from small factors and search their coefficients.
  Separate numerical matches, exact proofs and publication history.
- Plan. Enumerate normalized factorial products and reciprocal products.
  Compose them with powers of n, harmonic sums and integer linear combinations.
  Screen rational arguments. Recompute survivors with rational error bounds.
  Remove duplicates and compare promising candidates with published formulas.
- Scope. Keep the search outside the trusted kernel. Do not import numerical
  results into the proof library. Record the measured search and misses below.

#### 15.1 First scan

- Rust generated 321 factorial products, 3,048 signed arguments and 22,077
  weight expressions. This gives 21,600,313,416 combinations before filters.
  The 32-worker scan took 11.438 s. It emitted 23,987 proposals.
- Independent rational bounds retained 631 rows at residual below 10^-500.
  The check took 4.238 s with 24 workers. Many rows are linear combinations.
  These counts precede reduction. The first mixed-factor pi candidate,
  (10n-1)/binom(4n,2n), appears on page 3 of arXiv:2506.01870.
- Next. Extend the weights to shifted denominators. Reduce the output by
  exact linear dependence and review the survivors.

#### 15.2 Search results and replay

The [Rust generator](../crates/discover/src/bin/auto_series.rs) uses integer
exponents to compose factorial ratios. Mode 1 adds shifted denominators.
Mode 2 uses the 44 nonconstant product and argument pairs that passed the
earlier checks. It generates three-part weights with no prior coefficients
or target labels. See the [run instructions](../tools/v7/auto_series/README.md).

| Stage | Combinations before screening | Proposals | Numeric | Repeats | Linear combinations | Retained |
|---|---:|---:|---:|---:|---:|---:|
| Base | 21,600,313,416 | 23,987 | 631 | 0 | 559 | 72 |
| Shifted | 105,434,812,560 | 111,382 | 107 | 32 | 7 | 68 |
| Adaptive | 663,420,384 | 1,609 | 621 | 0 | 606 | 15 |
| Total | 127,698,546,360 | 136,978 | 1,359 | 32 | 1,172 | 155 |

- The totals omit the smaller, overlapping pilot scans. The shifted run took
  52.150 s with 32 workers. Its check took 6.228 s. The adaptive run took
  11.504 s with one worker. Its check took 4.727 s. Both checks used 24 workers.
- The screen used 18 targets. It can miss a match. A screen rejection does
  not disprove a formula. The checker bounded the absolute residual of each
  retained relation below 10^-500 with integer intervals and a tail bound.
- The reducer used exact partial fractions and rational elimination.
  The 155 [retained rows](../tools/v7/auto_series/CATALOG.md) cover 17 target
  expressions. Other transformations can relate them. At least 14 reproduce
  earlier project series. Do not add the count to older totals.
- A fresh build and replay in results/discovery/auto-replay.J7rYu1vl matched
  all three proposal files, all three interval output files and the complete
  reduction table byte for byte. The first run is in results/discovery/auto-series.
- Three Rust tests and five Python tests passed. A changed target
  coefficient failed the check in each of the 155 retained rows. A direct
  factorial test caught an error in the manual expansion of row 137. The
  numerator is 22n-1. The corrected test passed at 2,400 and 2,500 terms.
  The archived generator output did not change.

#### 15.3 Mathematical review

- The [literature review](../tools/v7/auto_series/REVIEW.md) found precedents
  for selected rows. These include row 137 for Catalan's constant and rows
  144, 149 and 152 for zeta values. The review does not cover every row.
- Rows 147 through 149 use the same harmonic weight. Dividing the summand
  by n leaves the first sum unchanged. A second division gives 7 zeta(3)/4.
  The [written derivation](../tools/v7/auto_series/DERIVATION.md) uses a beta
  integral and summation by parts. Earlier inverse binomial sums imply these
  values. They remain numeric in the machine archive.
- Row 135 for ln(2) passed the recurrence and direct factorial checks.
  The targeted search did not identify an exact precedent. Novelty is
  unknown. No world-first claim or trusted proof import was made.
- Open work. Check row 135 against transformed hypergeometric families.
  Extend reduction to shifts and telescoping. Review the remaining rows
  before any priority claim.

#### 15.4 Final checks

- The direct test compared 40 terms of row 135 with its shifted recurrence.
  The factorial and recurrence forms agreed exactly. The extra search used
  the parameters 7/6, 11/6 and the shifted numerator 20m+19.
- Rustfmt, standalone Clippy with warnings denied and Ruff passed on the
  new code. The first Cargo test could not find static OpenBLAS. The retry
  used a local library path under results/discovery/auto-series/libs after
  a SHA-256 check against Ubuntu package metadata. All three tests in
  cargo test --offline -p discover --bin auto_series passed. The replay
  script uses rustc directly and has no OpenBLAS dependency.

#### 15.5 Formula 135. Written proof and priority search

- The [proof](../tools/v7/auto_series/PROOF_135.md) evaluates the series
  exactly as ln(2). A beta integral gives each term. A geometric series
  gives a rational function. Its integral is half the logarithm of 4.
  The absolute error after N terms is at most (3/2) times 4^(-N).
- Seven tests passed in test_series.py. Two added tests check the first
  40 polynomial integrals with exact fractions and the polynomial identities
  by interpolation. Ruff checks passed. The tests do not verify the
  analysis. The archive retains the level `numeric`. No kernel change.
- The [extended review](../tools/v7/auto_series/REVIEW.md) compares the other
  binomial form with Chu and Zhang (2014), as quoted by Hou and Sun.
  Zuniga (2025) gives the coefficient family and the beta integral method.
  The review derives the relevant complex parameter and explains the
  convergence restriction. No exact earlier statement was located.
  Priority remains open. The earlier open item on transformed families
  now has a partial answer.

## 16. V8 — Automatic discovery of formula families

Status is in progress. See section 16.5. The first goal is to infer
one parameter law, predict unseen cases and replay a proof on its full
domain. The search and replay must run offline without a language model.
Use exact rational arithmetic for decisions. Keep V7 sealed data isolated.

### 16.1 Baseline and evaluation

- Freeze the 155 V7 series, their identifiers and their evidence levels.
  Record input hashes, search bounds, resource limits and output order.
  Account for every row, including unsupported forms and timeouts.
- Keep evaluation data outside discover. Split equivalent forms together.
  Reserve unseen parameter values for prediction and entire families for
  transfer tests. Freeze predictions before evaluation. Record prior human
  knowledge of row 135. Use it only as a regression case.
- Start with the series for ln((1+x)/(1-x)) on -1 < x < 1.
  Give the search exact series data at x = 1/3, 1/2, 2/3 and 3/4.
  Reserve 0, -1/2 and 4/5 for evaluation. Test rejection at both endpoints.
  This public example tests the pipeline. It cannot measure blind discovery.

### 16.2 Infer a family in Rust

- Extend discover/src/generalize. Reuse expression alignment and rational
  linear algebra. Encode the first term, the ratio of consecutive terms,
  the start index, the target and the domain. Handle zero terms separately.
  Preserve boundary terms when an index changes. Keep harmonic rows in a
  separate group until the search supports their recurrences.
- Group compatible structures. Fit changing coefficients with rational
  functions of one parameter. Start with degree at most two in each part.
  Reject poles and record ambiguous fits. Request more samples from the
  generator when the equations do not determine a unique reduced function.
  Keep competing structures visible. Check the result by exact substitution.
- Pass when the example predicts all reserved values with valid tail
  bounds and rejects both endpoints. Include tests for a changed term,
  a missing initial term, a pole and a fit that fails on a reserved value.

### 16.3 Generate and replay proofs

- First prove a finite sum with an explicit remainder. Bound the remainder
  on the stated domain and prove its limit. Connect the limit to the target
  logarithm. List any missing analysis rules before extending verify.
- For row 135, search for beta integral parameters from the term ratio.
  Solve for the polynomial weight. Derive a geometric bound, factor the
  denominator and search for a logarithmic derivative. Supply no fixed
  polynomial, parameter solution or row-specific rule to the generator.
  Compare the output with the written proof only after generation.
- Keep proof search in discover or prover. Put certificates in proof.
  Replay with verify alone. Require a sound derivation for each analytic
  step. Keep specialized series identities out of the trusted kernel.
  Reject changes to the domain, bound, coefficient, endpoint or target.
  Only complete replay permits the level `proved`. Record an unsupported
  step explicitly. A numerical match retains the level `numeric`.

### 16.4 Evaluate and expand

- Run all 155 rows under a fixed budget. Report rows and distinct families
  separately. Publish coverage, unresolved steps, failed predictions, time,
  peak memory and replay outcomes. Give each statement one evidence level.
  Require zero accepted invalid certificates in the negative tests.
- Compare with V7 under equal CPU budgets. Measure distinct families with
  successful replay and unseen predictions per CPU hour. Replay twice and
  compare canonical outputs. Keep the benchmark runner independent.
- Use only replayed laws as lemmas. Generate fresh parameter values and
  search for a second family outside the development examples. Record a
  zero result if none survives. Review equivalent forms and prior literature
  separately from correctness. Keep V7 open items in section 13 visible.
- Release goal. Replay one full parameter theorem and reproduce row 135
  automatically. Report blind transfer as a separate result. A claim of
  autonomous discovery requires a successful independent held-out case.

### 16.5 Implementation log

- Started V8. The frozen input is tools/v7/auto_series/retained.jsonl.
  Its SHA-256 is 274bceea35169a0df989796f6670e62f6e33ba42cf042f736f81bf53c356a3dd.
  The existing PCF replay checks a different statement. The new obligations
  are a finite derivative remainder and a beta moment recurrence with a
  uniform geometric bound. Both require a target and endpoint check.
- First run. The exact fit recovered the ordinary and odd logarithm laws
  from four training points each. The replay checked three interior points
  and both excluded endpoints per law. The catalog grouping step recovered
  the odd law from rows 74 to 77 with integer multipliers 1, 1, 2, 2.
- The first moment search accepted 11 of 40 normalized recurrence goals.
  Row 135 gave a = 2, b = 1, d = 2, scale = -27/16 and the coefficients
  (-3/16, 0, 27/16). The search received the terms through the recurrence.
  It did not receive the written proof. This is a regression result.

#### 16.6 V8 first implementation and measured results

- [Run instructions and mathematical basis](../tools/v8/README.md).
  [Row index and integral coefficients](../tools/v8/RESULTS.md).
  The Rust [search](../crates/discover/src/generalize/series.rs) and
  [proof construction](../crates/proof/src/series.rs) use exact arithmetic.
  A [separate executable](../crates/verify/examples/v8_replay.rs) checks the
  statements with [verify](../crates/verify/src/series.rs). It reads the
  original catalog independently of the Python and SymPy conversion.
  The experiment runs without a language model.
- The two catalog groups recover the ordinary logarithm expansion from
  rows 13, 17, 19 and the odd expansion from rows 74 through 77.
  A recurrence fixes the first term shape and the geometric factor.
  The fit uses at least three distinct inputs for a linear fractional
  target. The separate sample experiment still requires four inputs.
  Both paths returned the same two laws on the open interval (-1,1).
  All six interior checks and four endpoint exclusions passed.
- The initial reverse search recovered 18 of 36 generated recurrences.
  A weight can have the same moments as a different polynomial. A second
  search for a rational factor of the geometric denominator resolved the
  ambiguity. The final search replayed all 36. The generator used the two
  catalog laws, six exponent pairs and x = 1/5, 2/5, 3/7. The proof search
  received only recurrence statements. These are derived examples.
- The final moment search replayed 17 of 40 catalog recurrences. Reuse of
  the two catalog laws replayed 32 of 32 eligible combinations. Seven
  rows passed both methods. There are 42 distinct catalog rows at level
  `proved` in this scoped analytic replay. The 113 remaining inputs retain
  level `numeric`. The first applicable reason was harmonic structure (38),
  another target (57), a weight sign filter (2) or no witness (16).
  Search failure does not disprove a formula. The V7 archive is unchanged.
- Row 135 passed from its original catalog data. The search recovered the
  logarithmic primitive with F = 1 + 3t/2 + 3t^2/2, G = 1 - 3t/2 + 3t^2/2
  and power 2. The ratio changes from 1 to 4. The value is ln(2).
  The analytic replay rules use the beta recurrence, finite differentiation,
  geometric bounds and the fundamental theorem of calculus. They extend
  the trusted analytic checks. They do not change L0 or import any lemma
  into the proof library. Independent mathematical review remains open.

#### 16.7 Reproduction and open work

- Run bash tools/v8/run.sh. Both passes under results/v8/replay.63lENlsy
  matched byte for byte across 21 files. The generated row index matched
  tools/v8/RESULTS.md. The 40-goal moment searches used eight workers
  and took 0.573 s and 0.554 s of wall time. Peak child RSS for the two
  experiment passes was 55,296 and 57,344 KiB. These times exclude the
  build, normalization, fresh examples, composition and independent replay.
- All 253 changed inputs were rejected. These include 49 changes to
  original catalog coefficients. The audit requires a normal rejection.
  An earlier test accidentally replaced a polynomial with itself. We
  corrected that mutation before counting the result.
- An early test build overlapped a type addition. The next workspace
  run crashed in OpenBLAS dgemm with the old V7 library override.
  The standard build without that override passed all 73 tests in
  cargo test --offline --workspace --lib -- --test-threads=1.
  Cargo fmt, Clippy with warnings denied on the affected libraries and
  V8 binaries, and Ruff passed. The full integration suite was not run.
- Open work. The two recovered laws are known. No blind family transfer
  or literature priority result is claimed. The target of ten families,
  an isolated transfer experiment and an equal-CPU comparison with V7
  remain open. Extend support to other constants and the unresolved
  weights. Retain ambiguous alternatives and automate additional sampling.
  Preserve the earlier V7 holdout and review requirements.

## Selected results before study 217

- [Thirty public replay scripts](../tools/v9/INVENTORY.md) exercised 61
  modes. A review grouped these into 27 candidate proof steps. The
  4,647 input records include controls and exclusions. The target of
  30 distinct reusable templates remains open.
- [Grid deletion](../tools/v9/evaluation/methods/SIMPLEX.md) matched all
  16,448 direct rank checks. [Four counting rules](../tools/v9/evaluation/methods/COUNTS.md)
  matched 232 further predictions. The matching shortcut worked on
  99.13% of matchable probe sets at six variables and 31.21% at 4,096
  for degree one. Rust checked 48 counts. The limit has a written proof.
- [The frozen test](../tools/v9/evaluation/methods/RESULTS.md) passed all 40
  inputs. The learned order, best fixed order and median shuffle used
  498 queries each. One construction explained all 640 costs. The
  ten independent test groups remain open.
- [Two directions](../tools/v9/evaluation/methods/DIRECTIONS.md) recovered
  20 ambiguous polynomials. Connected probes cut point tests from
  5,665 to 334 with the same 334 replies. All 30 controls with zeros
  required the backup grid. Direct interpolation improved median CPU
  2.42× on the 20 cases and 1.12× on controls. One control run slowed.
- [Endpoint relations](../tools/v9/evaluation/methods/SIMPLEX.md#study-210-generate-all-choices-on-the-outer-layer)
  gave 13,824 grids in three variables at degree two with inner points
  fixed. The grids give no extra formula credit.
- [Removing related products](../tools/v9/PRODUCT_GROUPS.md#study-195-remove-all-examples-connected-by-products)
  erased the first-attempt gain from 31 to 33. [Reversing the variable](../tools/v9/PRODUCT_GROUPS.md#study-196-reverse-the-variable-of-integration)
  converted all 15 eligible moment proofs. A [shared logarithm](../tools/v9/INDEPENDENCE.md#study-197-check-the-logarithmic-primitive)
  joins the last two groups for tests that learn from the primitive.

- [Tail comparison](../tools/v9/PRODUCT_GROUPS.md#study-191-bound-every-rational-correction-for-matched-products)
  found 67 links and 4,493 exclusions on 96 proved rational rows. The
  59 groups depend on the allowed changes. They can share a proof method.
  The [three numeric rows](../tools/v9/PRODUCT_GROUPS.md#study-192-try-the-three-unproved-rows)
  have no link to those 96. A [matching path](../tools/v9/PRODUCT_GROUPS.md#study-193-remove-all-members-of-each-target-group)
  remained for 86 of 95 eligible rows after excluding related tails.

- [Odd powers](../tools/v9/TRACE_PAIRS.md#study-186-check-that-no-match-is-missing)
  gave 1,025 checked pairs through denominator 65,536. At limit 128,
  complete replay and generation took 29.445 ms versus 1,439.819 ms
  for direct search and replay. The [polynomial rule is known](../tools/v9/TRACE_PAIRS.md#study-187-identify-the-polynomial-rule).
  All pairs share a construction. They give no distinct formula credit.

- [Shift search](../tools/v9/DOUGALL.md#study-165-try-both-starts)
  proved row 115 and gave second proofs for rows 132 and 134.
  [Product recovery](../tools/v9/PRODUCT_GROUPS.md) covers all 155 rows.
  Rows 87, 136 and 138 have numerical evidence only.
- [Reverse search](../tools/v9/DOUGALL.md#study-166-generate-series-from-the-two-starts)
  tried 16 directions. One had a pole at the start. Four repeated the
  starting sums. Five matched catalog entries directly. Another was
  [row 13 grouped in pairs](../tools/v9/BOUNDARY.md#study-173-group-consecutive-terms-at-different-rates).
- [Grouping with a rational correction](../tools/v9/BOUNDARY.md#study-174-exclude-grouping-at-any-positive-integer-stride)
  cannot link the remaining five to any of the 99 rational rows.
  A [2010 paper](../tools/v9/DOUGALL.md#study-175-check-publication-history-after-grouping)
  contains the Catalan series starting at 19/18. Publication history
  remains open for four cases. No novelty claim.
- [Two logarithms](../tools/v9/CENTRAL.md) gave a second proof of the
  series starting at 23/32. Among 1,259 fractions the reverse search
  found 12 rational square roots and one irrational case at t = 1/2.
  Rust replays each series. The general classification has a written proof.
- [Minimum order proofs](../tools/v9/EXCEPTIONS.md) cover every real
  parameter in the tested systems. Reuse matched 270 profiles and
  reduced median CPU from 2.607 to 1.998 seconds. Fresh search
  confirmed all 81 predicted order changes in 42 systems.

**What counts.** The [feedback review](../tools/v9/FEEDBACK.md) covers
studies 1–148. It counts 129 rounds, excludes 17 and defers two.
All 37 checks passed together. Some changes came from people.
[Shared steps](../tools/v9/INDEPENDENCE.md) reduce six public catalog
groups to three. The stricter angle check leaves two. None is an
unseen test. [Removing a whole product](../tools/v9/PRODUCT_GROUPS.md)
leaves a matching proof path for 73 of 152 proved rows.

## V9 study records


- V9 start. Archived the previous 634 lines without changes. No V9
  benchmark credit carries over from V8.

### Pilot 1. Does replay history improve search order?

- [Rust search](../crates/discover/src/bin/v9.rs) ranks moment shapes by
  past successes and failures for the same recurrence degrees and sign.
  It checks prior witnesses again. The [driver](../tools/v9/loop.py) runs
  independent replay before saving a checkpoint. Fixed-arm results never
  enter adaptive history. Both arms use at most 24 shapes per goal.
- Seed replay reproduced the 17 moment proofs on 40 V8 inputs in 1,909
  shape attempts. Two replayed catalog laws generated 12 goals per batch.
  Table entries give successful replays and total shape attempts.

| Batch | Parameter | Fixed | Adaptive |
|---|---|---|---|
| 1 | 1/6 | 3 / 275 | 1 / 284 |
| 2 | 2/7 | 3 / 275 | 10 / 178 |
| 3 | 3/8 | 3 / 275 | 10 / 81 |
| 4 | 4/9 | 3 / 275 | 12 / 26 |
| 5 | 5/12 | 3 / 275 | 11 / 45 |
| 6 | 5/13 | 3 / 275 | 11 / 44 |
| Total | 72 inputs | 18 / 1,650 | 55 / 658 |

- The first batch regressed. The later batches reused related examples.
  This measures search order on derived cases. It gives no blind transfer,
  novelty or CPU speedup result. Count one pilot, not six independent
  research milestones. No new family or template credit.
- Resumed after batch 3. A fresh run matched every checkpoint byte for
  byte. [History tests](../tools/v9/check.py) rejected a duplicate attempt
  and a corrupt witness. V8 cold replay matched. Rustfmt, targeted Clippy
  and Ruff passed. Full workspace tests were not run for this pilot.
- Reproduce with the V8 toolchain. Run these commands from the root.
  The original directories were results/v9/pilot and results/v9/repeat.

```sh
cargo build --offline --release -p discover --bin v8 --bin v9 -p verify --example v8_replay
python3 tools/v9/loop.py results/v9/pilot --rounds 3
python3 tools/v9/loop.py results/v9/pilot
python3 tools/v9/check.py results/v9/pilot
python3 tools/v9/loop.py results/v9/repeat
diff -r results/v9/pilot results/v9/repeat
```

**Next action.** Diagnose the first-batch regression and 17 adaptive misses.
Compare failure-only and success-only feedback. Measure end-to-end CPU
including replay. Freeze a structurally separate test group before tuning.

### Study 2. Separate positive and negative feedback

- Froze [ten structural groups](../tools/v9/evaluation/PROTOCOL.md) before
  changing the pilot policy. These extrapolate the two development laws.
  They do not qualify as ten independent mathematical families.
- [Paired development run](../tools/v9/study.py), results/v9/study/ablation.
  Replays out of 72 at 24 shapes per input were fixed 18, success only
  18, failure only 36 and mixed 55. Batch one gave 3, 3, 1 and 1.
  Negative feedback demotes shapes that work for another recurrence with
  the same degrees and sign. Positive feedback alone stops exploration.
  Test a finer structural ranking before opening the frozen groups.

### Study 3. Rank by rational factors

- For each rational root, count zeros minus poles modulo integer shifts.
  A rational shift quotient cancels within each class. A bounded scan
  ranks candidates and never rejects them. Both structural and hybrid
  rankings replayed 70/72, including all 12 in the first batch.
  Structure alone used 154 attempts. Mixed feedback reduced this to 130.
  See results/v9/study/structure. Both missed index 7 at 5/12 and 5/13.
  The rational factor scan stopped at 128. The root denominators of the
  geometric argument are 144 and 169. Test an exact monotone search.

### Study 4. Exact root recovery and transfer

- Binary search on the strictly increasing integer denominator replaced
  the bound of 128. Integer Horner evaluation reduced ranking overhead.
  Both structural policies reached 72/72 in development. All four
  generalization unit tests passed in the workspace build. A standalone
  package build had failed to locate the OpenBLAS static archive.
- Frozen test, results/v9/study/transfer. At 24 attempts, fixed, mixed,
  structural and hybrid replayed 0, 4, 20 and 20 of 20 respectively.
  All reached 20 with the full search. Full search CPU seconds including
  replay were 3.953, 3.065, 0.844 and 0.960. History added overhead on
  transfer. The structural rule alone accounts for the coverage gain.
- Under the predeclared two CPU seconds per development stream, completed
  batches gave 9, 57, 48 and 72 proofs. This is one machine run on related
  data. The 10× target and independent theorem transfer remain open.

### Study 5. Recover telescoping proofs

- [Transport search](../tools/v9/transport.py) fitted a rational boundary
  from finite partial sums. The independent verifier replays the source
  proof and checks the difference identity, denominators and endpoints.
  All 12 witnesses replayed. All 48 mutations failed. Five rows already
  had composition proofs. Rows 64, 69, 105, 122, 139, 153 and 155
  increased catalog coverage to 49/155. These are equivalent sums.
  See results/v9/transport1/links.json. No novelty credit.
- Next test. Extend the primitive search to rational arctangents. Require
  a positive denominator on the whole interval, an exact derivative,
  an explicit principal angle endpoint and a separate target tag.

### Study 6. Arctangent primitives

- [Mathematics and commands](../tools/v9/README.md). Added the arctangent
  derivative and principal endpoint checks for pi divided by a square root.
  Fixed the Taylor recurrence for nonzero constant terms. The first run
  changed the V8 row index. Restored its historical search profile and
  retained the larger V9 scope. The V8 report and 253 rejections matched.
- Results in results/v9/transport2 and transport3 were byte-identical.
  35 direct proofs and 17 transfers passed. The union with 32 earlier
  compositions contains 70 distinct catalog rows. All 68 transport
  mutations failed. Do not count equivalent sums as new theorems.

### Study 7. Integer domains and harmonic prefixes

- A term ratio can change sign between consecutive integers. Replay now
  tests the finite prefix and proves the remaining tail has no poles.
  A genuine integer pole still fails. Splitting the even and odd parts of
  H_(2n) recovered two more sums. Direct replay and transport added rows
  33, 57, 61, 62, 70 and 71. [Catalog](../tools/v9/CATALOG.md) reached 76/155.
  All 84 boundary mutations and 148 direct mutations failed. The complete
  library run before this change passed 76 tests. Focused series tests,
  Clippy and Ruff passed after it. Results in results/v9/catalog1.
- Next step. Several unresolved steps share the central binomial factor.
  Test the binomial expansion of an inverse square root, its derivative,
  its principal endpoint and transfer to comparable recurrences.

### Study 8. Binomial moments

The extra central binomial factor increases the recurrence degree bound
by one. The integral substitution and endpoint tests recovered rows
82, 83, 84 and 86. See results/v9/catalog2. The union reached 80/155.
Replay rejected 164 direct and 84 transfer mutations. The ordinary
boundary search failed for four related series. Fitting a single
rational boundary did not account for a nonzero initial value.

### Study 9. Compensate the initial value

Fit the boundary and a polynomial multiple of the base series at the
same time. Prove that this multiple sums to the missing initial value.
Rows 85 and 93 depend on 86. Rows 111 and 113 depend on 82.
In that order the fitted boundaries are 2m+2, 4m+2, 8m+5 and −10m−4.
See results/v9/catalog3. All 205 direct and 112 transfer mutations
failed. The V8 comparison still rejected 253 mutations.

### Study 10. Square the integral

The power series for the square obeys a second-order differential
equation. The ratio of consecutive terms now has a different numerator
and denominator. The verifier checks the polynomial identity and the
principal endpoint. For a negative scale the double angle for cosh
avoids irrational intermediate values. Rows 4, 6, 8, 10 and 12 passed.
All 25 square mutations failed. See results/v9/catalog4. The previous
workspace library suite passed 78 tests. Targeted Clippy passed.

### Study 11. Power recurrence

The square operator sends an even power to the preceding even power.
The coefficient recurrence introduces elementary symmetric polynomials
in reciprocal squares. The first one is H2(n−1). Allowing two derivatives
recovered rows 22–25, 30, 46 and 51. All 35 mutations failed. The
combined result is 96/155 with 59 numeric. See results/v9/catalog5.
The V8 comparison again rejected 253 mutations.

### Study 12. Reverse generation from replayed power proofs

Seven verified sources generated six successive levels. Both complete
runs gave byte-identical evidence in results/v9/reverse1 and reverse2.
All 42 generated statements replayed. The angle and power identify 24
endpoint classes. A corrupt parent failed before generation. No extra
family credit or independent feedback round credit applies. The six
steps repeat one raising operation. The maximum order is eight.

### Study 13. Direct binomial weights

The first two Taylor coefficients recover a logarithm combination.
The exact differential identity and initial value prove it. An odd
reciprocal-square prefix reduces to the integral square. Rows 21, 28,
29, 48 and 49 raised the count to 101/155. All 25 new mutations failed.
The common replay driver gave byte-identical catalog6 and catalog7 in
results/v9. The three reverse runs matched. The previous library suite
passed 79 tests. The first two log certificates have equal endpoints.
They do not give two independent families.

### Study 14. Reuse squared sources

Made the transport input accept either a verified moment or a verified
integral square. No change to the rational boundary fit was necessary.
Rows 141, 143, 145, 150 and 154 reuse rows 8, 10, 4, 12 and 6 in order.
All 25 new mutations failed. Coverage reached 106/155. The pilot history
check matched V8 and rejected both corrupt histories. See results/v9/catalog8.

### Study 15. Multiply verified series

Cauchy products of rows 13, 19, 33, 75 and 77 recovered rows 26, 27,
34, 38 and 41, respectively. The five parents came from direct search.
All 25 new mutations failed. Runs in results/v9/catalog9 and catalog10
matched byte for byte. Each run rejected 452 corruptions across the
direct, transport, square, ladder, product and binomial checks. The
separate V8 regression again matched and rejected 253 mutations. The
reverse run in results/v9/reverse4 matched reverse1.

### Artifact audit

[Offline replay](../tools/v9/replay.py) requires the frozen V7 input,
the Rust verifier and the Python standard library. It read back 125
proofs for 111 rows from the [bundle](../tools/v9/proofs.json). There
were 97 single-proof rows and 14 with two methods. The other 44
rows were numeric. Five integrity tests rejected a missing row, an
unsupported upgrade, a wrong parent, a false conclusion and exchanged
row IDs. Workspace Clippy with warnings denied, Rustfmt, Ruff and eight
focused Rust tests passed. The workspace run began before the last
two extensions. Its slow synthetic generation test was still running
at the time of the audit. See results/v9/study/workspace14.log.

### Study 16. Remove individual parents and equivalent recurrences

[Parent removal](../tools/v9/ablation.py) tested 35 proofs from 22 selected
parent rows. All 35 replayed with the full history. Removing the selected
parent left two successful searches. Rows 34 and 106 used 57 instead of
33. Both parents normalize to the same recurrence. Removing each entire
parent class left zero successful searches for that method. Five rows
also have a separate composition proof. This measures dependence on
known parents within the two search methods. It gives no speedup estimate.

The Rust search now checks every supplied witness first and then merges
equivalent parents for products and transfers. Tests rejected a common
factor with an integer pole and unequal first terms. The original and
deduplicated runs matched in results/v9/ablation1 and ablation2. The
catalog also matched in results/v9/catalog10 and catalog11. Workspace
Clippy passed. The library run in results/v9/study/lib16.log passed 79
tests before this change. Both focused ranking tests then passed.

### Study 17. Infer a power recurrence

From 15 low-order observations per parent, exact nullspace search
recovered p/(dn+p) for both d=1 and d=2. The verifier proved the
domain and coefficient identity for all positive integer powers
starting with the verified parent. For p=5 to 12 and n=0 to 31 the
512 predicted rational coefficients agreed with direct convolution.
All 14 changes to the parent or multiplier failed. Outputs in
results/v9/powers1 and powers2 matched. This is one shared construction
on two known parents. The prediction set tests extrapolation to higher
powers. It does not test independent theorem families.

### Coefficient timing protocol

Compare direct rational convolution with inference plus recurrence
evaluation in the same Rust binary. Use both known parents, power 12,
and 32, 64 or 128 terms. Run five paired trials in alternating order.
Include process start, input and output, and all inference on each run.
Measure child user and system CPU time. Each output must agree with an
independent rational convolution. The comparison measures coefficient
generation only. Exclude the independent audit from both timings.

### Study 18. Coefficient cost

The [paired comparison](../tools/v9/cost.py) used exact rational
coefficients. Median child CPU times in milliseconds follow. The ratio
is direct CPU time divided by the time for inference and recurrence.

| Stride | Terms | Direct | Inference and recurrence | Ratio |
|---|---:|---:|---:|---:|
| 1 | 32 | 16.514 | 4.138 | 3.99 |
| 1 | 64 | 117.859 | 14.066 | 8.38 |
| 1 | 128 | 946.557 | 38.176 | 24.79 |
| 2 | 32 | 31.015 | 6.099 | 5.09 |
| 2 | 64 | 283.417 | 19.241 | 14.73 |
| 2 | 128 | 1984.239 | 73.006 | 27.18 |

All 60 outputs agreed with independent convolution. Raw samples are in
results/v9/cost1. Run `python3 tools/v9/cost.py results/v9/catalog results/v9/cost`
after the [catalog run](../tools/v9/README.md). The test only measures
coefficient computation for two related laws on one machine.

### Validation after the V9 studies

Catalog runs 11 and 12 matched. Three parent removal runs matched.
The workspace run recorded 209 passing tests and one ignored test.
The documentation step could not find the prover crate. A separate
workspace documentation run passed after a rebuild. The workspace run
started before the last extensions. Focused generalization tests,
workspace Clippy, Rustfmt, Ruff and offline proof replay passed after
the final changes. Logs are in results/v9/study.

### Study 19. Transfer across affine state systems

The [protocol](../tools/v9/evaluation/systems/PROTOCOL.md) separates
systems by dimension and the degree of their transition determinant.
An invertible rational change of state cannot change either invariant.
The groups are disjoint for this task. They share an elimination method.
No independent theorem family credit follows from the group count.

The [Rust search](../crates/discover/src/generalize/state.rs) evaluates
forward transitions on basis columns. Signed minors give a polynomial
relation. Forward differences recover integer coefficients. For a rank
defect, it tries smaller projections. The [verifier](../crates/verify/src/recurrence.rs)
accumulates rows backward. It checks the relation at one more index than
the degree bound. The relation holds for every state at every nonnegative
index. Prediction requires a nonzero leading coefficient at that index.

All arms replayed 24/24 development cases. The first run used 228 points
for the fixed arm and 126 each for static and reuse. The development data
also supplied parents. Only the next table measures transfer. We froze
the code, binaries, training and test fixtures before transfer. Landlock
blocked search access to files outside the allowlist. Test cases had no
group labels in the input. Raw runs are in results/v9/state-dev1,
state-dev2 and state-test1. One pass has 30 distinct tasks.

| Strategy | Passed per pass | Within 100 ms across five passes | Points per pass | Sum of median CPU ms | Groups faster than fixed |
|---|---:|---:|---:|---:|---:|
| Fixed | 30 | 150/150 | 345 | 159.194 | — |
| Static | 30 | 150/150 | 285 | 153.346 | 7/10 |
| Reuse | 30 | 150/150 | 240 | 163.432 | 4/10 |

Reuse saved 105 observation points but cost 4.238 ms more than fixed.
All 30 learned degree estimates matched the direct sum of min(j,l)
over j=1 to r, with l the number of nonconstant columns. A minor of
order j in one transition has degree at most min(j,l). Expanding
successive products by minors gives the same bound without history.
The transfer result gives no evidence of a CPU gain from reuse.
All arms produced identical proofs. The [independent audit](../tools/v9/state_audit.py)
verified 480 predictions outside the interpolation grid and rejected
90 altered or exchanged certificates. The separate tests rejected
invalid parents and singular predictions. Workspace Clippy passed.

### Study 20. Lift individual eliminations to a parameter law

The [search](../crates/discover/src/generalize/state_law.rs) interpolates
polynomial coefficients of the state identities in a free parameter x.
A failed symbolic check requests another exact specialization. The
[verifier](../crates/verify/src/state_law.rs) bounds the residual degree
by the largest coefficient degree plus the order. It checks enough
distinct values of x to prove the identity for every x. A vanishing
leading polynomial can prevent prediction at a particular parameter.

For two base recurrences, the five systems were the base, its running
sum, the differentiated state, a tensor product with the Fibonacci
transition and the sum of the product. The first invocation preceded
the end of compilation and produced no evidence. Runs in results/v9/lift2
and lift3 matched. All ten systems passed with 34 sample proofs in total.
The independent driver checked 432 predictions at x=-7, -3, 19 and 37
and n=23, 61 and 137. All 30 mutations failed. The ten systems include
two direct controls and derived forms. Do not count these as ten new
families. Inspection found common polynomial factors in all ten outputs.
The first system has a factor n that prevents prediction at n=0.

### Study 21. Remove common index factors

Adding n=0 to the prediction grid exposed 88 unavailable predictions
out of 576. The Rust search computes the monic greatest common divisor
of all index polynomials, grouped by shift and parameter power. It
divides only when each remainder is zero and all coefficients remain
integers. The verifier checks the resulting identity from scratch.
Coverage rose from 488 to 560 predictions. The remaining 16 involve
the derivative of the mixed system at zero. The leading coefficient
still vanishes. The proof cannot authorize division there. All 30
mutations failed again. Results are in results/v9/lift4 and lift5.

### Running sum comparison protocol

Start from the six verified base, derivative and product systems of
study 20. Compare direct elimination on the augmented system with
transfer of the parent identity by a first difference. Both methods
receive the same 100 ms CPU budget for each child. Count child user
and system CPU time for launch, discovery and final independent replay.
Replay the parent inside the transfer arm. Use five paired runs in
alternating order and sum per-case medians. Both arms use the same
final verifier on only the proposed law. Four sums were already seen.
The two sums of derivatives are extrapolations within those systems.
No independent family, blind transfer or novelty credit applies.

### Study 22. Transfer a running sum

If S(n+1)−S(n)=Y(n), substitute this difference in the verified
identity for Y. The new coefficients are consecutive differences of
the old ones with zero padding. Verify the full augmented matrix.
The [paired run](../tools/v9/prefix.py) in results/v9/prefix1 replayed
30/30 trials within budget for each method. Sums of the six median
CPU times were 41.306 ms for elimination and 23.500 ms for transfer,
a factor of 1.76. Transfer was faster on five systems. On the smallest
base it used 4.098 ms against 3.516 ms. Scope is limited to running
sums of the two development systems and their transforms.

### Study 23. A failed prediction gives a counterexample

The [gap search](../tools/v9/gaps.py) inspected the verified leading
coefficients after reduction. One vanished identically at index zero.
A nullspace search sought two trajectories with equal initial observations
and a nonzero constant separation at the next step. Independent replay
verified the polynomial difference vector (0,3,−3,3x−1) for all x.
The first four observations agree, and the fifth differs by 12.
The local uniqueness conjecture is disproved. The recurrence itself
remains proved. All four mutations failed. Runs results/v9/gaps1 and
gaps2 matched. This is a counterexample to prediction from a short
prefix. It is unrelated to novelty of a series or a continued fraction.

### Study 24. Prove minimum prefix lengths

[Minimum search](../tools/v9/minimum.py) uses the recurrence as an upper
bound and an exact ambiguity witness as a lower bound. It first solved
three of ten cases. A system can lose state information at its initial
step. Fitting the missing starting observations by polynomial combinations
of the prefix raised coverage to six. The first test of a one-observation
witness replaced its first entry by its existing value. We changed the
fault to add a nonzero higher term. All 30 actual mutations failed.
See results/v9/min1.json and min2.json. The mixed derivative requires
five observations for every fixed parameter. The [written argument](../tools/v9/OBSERVATIONS.md)
also gives an independent determinant proof. Four product cases still
have parameter-dependent leading coefficients. Test a rank proof with
separate cases at exceptional parameters.

### Study 25. Locate changes of rank

The new [rank search](../crates/discover/src/generalize/observations.rs)
selects a pivot at a trial parameter, interpolates its determinant and
factors it. It asks a separate minimum question at each root. The
verifier checks the polynomial identity, upper rank bounds and every
exception. All ten cases passed. The original six minimum counts agreed.
For the H product the count rises from two to three at zero. For the M
product it rises from four to five at −6. Accumulation adds one to
each count in these examples. All 48 corruptions failed. Three focused
tests, workspace Clippy and Ruff passed. See the [proofs](../tools/v9/profiles.json),
[worked example](../tools/v9/OBSERVATIONS.md) and results/v9/profile1.json.
The ten cases share two source recurrences. No new independent family
or feedback round count is inferred from the number of cases.

### Study 26. Replace the fixed Fibonacci transition

The [three-parameter calculation](../tools/v9/products/README.md) varies
both coefficients of the second transition with c,d nonzero. A rank
test at four observations gave c²+d(x+5). Reducing the next determinant
by that test left 2x+3 up to an invertible factor. When both vanish,
the third determinant reduces to −3d⁵. This proves all three minimum
counts 4, 5 and 6. The first method used fixed numerical parameters.
This method checks the complete real domain by polynomial identities.

The separate checker passed the [proof](../tools/v9/products/proof.json).
Direct rank checks gave 26, 10 and 3 cases in the three branches.
All eight mutations failed. The literature review identified Theorem 4.1
of Connelly et al. as a general criterion covering the four-row tests.
The special classification is a consequence of the same determinant
method. No priority or substantial candidate credit. The initial choice
of the product system and the decision to free c,d were manual. The
Rust engine found the tests and division certificates without an LLM.

The final focused run passed 17 library tests covering generalization,
state recurrences, observation ranks and series. Workspace Clippy with
warnings denied, Rustfmt and Ruff passed. The full workspace test suite
was not rerun after these changes. Independent replay still gave 125
series proofs on 111 rows. The product proof regenerated byte for byte.

### Study 27. Generate systems from a hidden direction

Study 26 gave a finite upper bound of six observations. The new
[reverse search](../crates/discover/src/generalize/reverse_state.rs)
uses that verified product structure to generate a system with a
persistent hidden direction. A known input can reveal the direction
at an arbitrarily late step. The engine found three valid single-entry
changes. The fourth gave d(c²+d), which can vanish. The row search
replaced this change with a different one that works for all nonzero
c,d. The [proof and replay instructions](../tools/v9/products/README.md#reverse-generation-from-a-rank-failure)
give the domain, count and failed example.

Independent replay accepted four certificates. The direct audit passed
240 rank checks and two controls for the failed change. It rejected 43
invalid cases. The generator rejected a damaged parent. All 22 verifier
library tests passed. Workspace Clippy, Rustfmt and V9 Ruff passed.
The full workspace test suite was not rerun. No catalog rows or
novelty credits were added. The four variants use one proof structure.
The search requires a constant factor with a unit entry. The checker
covers release after one or two transitions. The original exceptional
case needs a longer argument.

### Study 28. Distinguish delayed recovery from permanent loss

Study 27 left one change unresolved. A new search follows the hidden
direction through fresh inputs. It removes known nonzero factors and
solves a linear equation on each zero branch. It stops only when the
last test divides every remaining state component. Independent replay
checks the substitutions and all final products. The [full result](../tools/v9/products/README.md#when-a-later-input-destroys-information)
uses three tests. Direct ranks gave 216 cases at N+3, 144 at N+4,
24 at N+5 and 48 with permanent loss. Replay rejected 17 mutations.
The same search recovered the four earlier systems. These use one
construction and earn no additional catalog or priority credit.
The search handles constant matrices with one varying input. It can
miss a proof if elimination requires a nonlinear equation.

### Study 29. Bound the number of observations by polynomial degree

Study 28 allows an arbitrary sequence of inputs. Fixing a polynomial
degree gives a finite bound. The [written argument](../tools/v9/products/WINDOW.md)
uses a shifted row relation and a determinant degree bound. The Rust
engine generates examples by polynomial division. The separate verifier
checks individual windows by exact rank. Three-variable examples of
degrees 1 through 4 need 6, 9, 12 and 15 observations. Replay rejected
16 mutations. A second calculation agreed on 60 systems. Only 15
allowed full recovery. The stage 28 regression audit also passed again.

A standalone discover test build could not find static OpenBLAS.
The workspace configuration passed all ten generalization tests.
Clippy, Rustfmt and Ruff passed after fixing test error handling.
Full-text access for the initial literature search was incomplete.
No novelty credit. The next gap is sharpness in four dimensions.

### Study 30. Reach the four-variable bound

The [four-variable construction](../tools/v9/products/WINDOW.md#four-variables-at-degrees-1-through-4)
uses the same idea as Study 29. Prescribe the times when a hidden
direction persists. Polynomial division alone no longer sets all the
coefficients. The Rust generator solves the remaining linear equations
over the rationals. The mathematical design was manual. The engine
constructs the matrices and searches for a rank proof without an LLM.
Degrees 1 through 4 gave counts 10, 16, 22 and 28. All four reached
the upper bound. The combined audit passed eight proof replays and
60 controls. It rejected 32 mutations. This is one construction.
No claim for every degree or for priority. No series rows were added.

### Study 31. Prove existence in four dimensions for every degree

Study 30 did not explain whether the middle linear equations always
admit a solution or whether the hidden direction survives. The new
[written proof](../tools/v9/products/FOUR.md) varies the leading scale
of p. At the limiting parameter the odd and even roots alternate.
Positive weights prove independence of the equations, even after adding
one point evaluation. The engine can then avoid forbidden equalities
using a polynomial curve in the space of solutions.

A separate checker takes a hidden column and independent observation
rows. It accepted degrees 1 through 13, with 10 through 82 observations.
The audit rejected 65 mutations. Degrees 14 through 16 gave no proof
in the first search. The previous eight windows regenerated exactly.
All 12 generalization tests passed. This is one family. The universal
proof is handwritten. The comparison with Gaillard's Theorem 3 leaves
priority open. The next experiment will measure coefficient sizes.

### Study 32. Reduce coefficient size without changing proof limits

At k = 1 the degree 14, 15 and 16 examples had maximum coefficient
sizes of 1,117, 1,303 and 1,491 bits. The checker accepts up to 1,024.
The first repair applied bounded corrections along one direction at a
time. This increased the degree 14 size to 1,663 bits. Solving the
two projection equations together brought it down to 636 bits. The
other two fell to 740 and 838. No limits changed. The [replay audit](../tools/v9/products/FOUR.md#results-for-individual-matrices)
accepted 16 matrices, including minimum lengths of 88, 94 and 100.
It rejected 80 mutations. Independent forward determinant checks agreed.
The 13 generalization tests and 23 verifier library tests passed.
The full workspace test suite was not run. The next gap is evidence
for the harmonic sums in the series catalog. No new catalog credit.

### Study 33. Prove ten harmonic series

The [harmonic search](../tools/v9/HARMONIC.md) tried 34 public rows.
Parity relations covered 15 and 16. A change of variable to an angle
covered 31, 32, 42, 142, 147, 148, 149 and 152. The checker verifies
the coefficient split, angle and exact cancellations. Analytic rules
are justified in writing. The original V7 records remain numeric.
Fifty altered harmonic cases failed replay. All 125 previous proofs
were unchanged. The fresh bundle has 135 proofs for 121 rows.
The other 34 rows remain numeric. This crosses the coverage target.
It gives no independent family or priority count. Next, use the
distribution relations from the proofs to generate weights in reverse.

### Study 34. Recover harmonic weights from proof operations

The [reverse search](../tools/v9/HARMONIC.md#reverse-search) took only
the changes of index used in each verified parent. No factors gave
rank zero. Factor 2 gave two independent results. Factors 2 and 3
gave four. The separate checker accepted all 14 generated proofs
across four runs. All four damaged parents failed. An independent
rank test found no vector outside the original four-dimensional span.
No output counts as an additional theorem or unseen transfer.
The next search will use two-index cancellation for inverse binomial
weights with reciprocal squares.

### Study 35. Recover two-index telescoping pairs

The [two templates](../tools/v9/WZ.md) come from a 2008 paper. The engine
solved for three polynomial factors. Five proofs cover rows 2, 10, 45,
52 and 60. Row 10 already had a proof. All 135 earlier witnesses stayed
unchanged. The full bundle now has 140 proofs on 125 rows. Thirty rows
remain numeric. The catalog audit rejected 25 damaged two-index cases.
An old negative test assumed row 2 was numeric. It now removes its
proof before making the invalid claim. An added test tries every numeric
row. All 12 bundle tests and 17 generalization tests passed. Workspace
Clippy, Rustfmt and Ruff passed. These are reproductions. The next step
is to extract higher coefficients and change the summation path.

### Study 36. Change the summation path and extract higher coefficients

The [path experiment](../tools/v9/PATHS.md) uses rows 2 and 10 and
the product pair in row 45. Search updated power series by rational
ratios. Replay used direct integer products. All 180 intervals passed
and agreed with a separate Euler transform. Replay rejected 24 damaged
cases. At 96 steps the selected paths gained 15, 15 and 32 decimal places
over the corresponding axes. The search evaluated every endpoint
before excluding long words. Its cost motivates a learned selection rule.
No independence or priority credit for these rearrangements.

### Study 37. Learn a ratio that selects the best base bound

The [ratio check](../tools/v9/PATHS.md#learn-the-base-order-rule) used
degree bounds and positive finite differences. It certified two rational
laws for every integer budget. All 357 predictions at budgets 10 to 128
matched independent factorial scans. Replay rejected 60 mutations.
The rules agree for the two factorial parents. The proof applies to the
base error bound. It does not establish the same optimum for later powers.

### Study 38. Separate reuse cost from the choice of search algorithm

Every method gave the same 119 endpoints per parent. Across the six
orders of execution, the initial fit to reuse CPU ratios were 2.17, 2.30
and 3.88. The fit method checked the accepted rule twice. After removal
of the extra check, the corrected ratios were 1.90, 1.83 and 3.34. The [measurement](../tools/v9/PATHS.md#cost-of-selecting-an-endpoint)
includes verification. The larger scan gap includes a change of algorithm.
One transfer uses row 2 to choose endpoints for row 10. No independent
transfer or theorem-search gain is inferred. Next test higher coefficients.

### Study 39. Select endpoints for higher powers

[The base rule failed at one budget](../tools/v9/PATHS.md#select-an-endpoint-for-several-powers).
For row 45 at 11 steps, including ζ(6) moved the optimum from 8 to 7.
The revised method checks earlier endpoints until the base bound rules
out all remaining choices. It matched 2,499 exact choices with 1,739
bound vectors against 24,633. The 19 generalization tests passed.
This improves a bound search and adds no theorem families.

### Study 40. Remove one proof method at a time

[All nine reduced bundles passed replay](../tools/v9/README.md#dependence-on-proof-methods).
Without logarithm and arctangent search, coverage fell from 125 to 68.
Of the 57 lost rows, 25 lost a required parent. The three best methods
together cover 84 rows. Each method is needed for full saved coverage.
Alternative proofs could change these results. The next test should
separate changes of parameters from changes of proof structure.

### Study 41. Group verified calculations by their steps

[The group index](../tools/v9/structures.json) has 22 groups for 140 proofs.
Twenty groups repeat. The groups share operations, so this gives no
independent family count. Rows 96 and 114 both contain the coefficient
C(3n,n) times (64/729)^n. Test whether one algebraic generating function
can explain both weights. Both rows still have numeric evidence only.

### Study 42. Integrate the binomial generating function

[Two rational antiderivatives](../tools/v9/BINOMIAL_LOG.md) passed
polynomial checks for h=1 through 12. The new method proved 96 and 114.
The other 153 catalog entries were unchanged. Replay accepted 142 proofs
on 127 rows. The 28 remaining rows have numeric evidence. All ten altered
cases failed. The 20 generalization tests and 14 bundle tests passed.
The updated dependency scan covers 1,024 subsets and 23 groups of steps.
Both new rows use h=1 and r=1/3. There is no priority claim.

### Study 43. Reverse the binomial calculation

The [reverse search](../tools/v9/BINOMIAL_LOG.md#reverse-search) solved
for two weights at 36 points. It reproduced the exact goals for rows
96 and 114. One 261-bit coefficient initially failed the 256-bit limit.
Scaling the equation fixed the representation. A test still rejects the
oversized version. All 72 generated equations passed independent replay
and direct rational interval checks with 27 to 129 terms. All 21
generalization tests passed. No new catalog rows or independent laws
are counted. The remaining 28 rows need different proof methods.

### Study 44. Screen for beta integrals

For each rational weight the shift from n to n+1 adds zeros and poles
in matching classes modulo one. Count the remaining linear factors in
the term ratio by their offsets modulo one. Compare those counts with
B(an+u,bn+v), where B denotes the beta integral. Try nonnegative a,b
with 1 ≤ a+b ≤ 12. Use 0 < u ≤ 1 with denominator at most 12 and
v equal to 1 or 1−u, with v positive. These choices permit rational
substitutions. Integer shifts are invisible to the test.

[Six of the 28 rows](../tools/v9/beta_screen.json) matched. They were
79, 92, 104, 112, 121 and 133. Six harmonic rows were outside this test.
Sixteen rational rows had no match in the grid. A match is necessary
for this representation. It does not prove the sum. Row 133 needs
a squared target. Try the five angle rows first.

### Study 45. Cancel factors and check a limiting angle

[Five new catalog proofs](../tools/v9/README.md#recover-missing-angle-proofs)
passed replay. Four use the limit at π/2. The test rejected an interior
zero even when it canceled algebraically. All five changes were upgrades
from numeric evidence. No other bundle entry changed. The full replay
gave 147 proofs on 132 rows and 23 numeric rows. It rejected 230 changes
to the 46 direct proofs. The updated audit gives 23 groups of proof steps.

### Study 46. Recover two weights by dilogarithm cancellation

[Row 133](../tools/v9/DILOG.md#row-133) passed. With scale one, search
recovered weights 3/4 and 1 and a result of −π²/12 before rescaling.
The checker rejected five altered cases. All other bundle entries
stayed unchanged. The complete bundle has 148 proofs on 133 rows.
The 22 remaining rows have numeric evidence. The 16 bundle tests and
22 generalization tests passed. All 2,048 subsets of the 11 methods
were evaluated. There are 24 groups of steps and 21 repeat. This
method has only one successful scale. Test transfer next.

### Study 47. Test transfer of the logarithm step

[Exactly one of 359 reduced scales](../tools/v9/DILOG.md#why-this-method-stops-at-one-rational-scale)
passed. The monic polynomial for the required logarithm relation proves
that any admissible rational scale must be one. Extending the exponent
range cannot fix this. Do not count the fitted rule as evidence for
transfer. Look for products of two beta integrals next.

### Study 48. Screen products of two beta integrals

[The pair search](../tools/v9/beta_pairs.json) matched 7 of the 16
rational rows left after Study 44. The other six numeric rows have
harmonic weights. The search subtracts the first factor signature and
looks up the remainder. It ignores empty signatures. The ordering uses
the sum of polynomial degrees after rational substitution. Rows 138 and
140 admit only one pair of signatures in this grid. They share the same
factor twice. A signature match alone does not prove an integral or a
sum. Use these two rows to test a direct reduction.

### Study 49. Recover weights from equal beta factors

[The component calculation](../tools/v9/BETA_PAIR.md) removed one of
two integrals. With four terms the search retained 33 and 2 candidates.
At eight terms it retained one for each scale. Both survived to 120 terms
and reproduced the first 120 terms of rows 138 and 140 exactly in sum.
The design used public formulas. The script compared the answers only
after selection. This is numerical evidence. Neither infinite sum has
a checked proof. The next gap is the remaining integral.

After Study 49 all 105 workspace library tests passed. The 16 bundle
tests passed. Workspace Clippy, Rust formatting and V9 Python lint passed.
The full integration suite was not run in this pass.

### Study 50. Infer a shifted factorial cancellation

[Row 140](../tools/v9/SHIFTED_WZ.md) passed replay. Hou and Sun give
the starting function and cite the identity. The engine fitted a cubic
numerator and linear denominator from 25 samples. Independent replay
checked a polynomial identity on 49 points and the boundary on five.
Reverse fitting gave weights 11/4 and 2 for ζ(3). The 18 bundle tests
passed. The other 154 entries were unchanged. The bundle has 149 proofs
on 134 rows. The audit covers 4,096 subsets and 25 groups of steps.
The beta integral itself remains unevaluated by that method.

### Study 51. Transfer the shifted proof to higher orders

[All 162 intervals](../tools/v9/SHIFTED_WZ.md#reuse-at-higher-orders)
contained independent rational Euler–Maclaurin intervals. At 48 terms
the least precise case had width below 10^−48. A fixed shift leaves
the geometric ratio at 1/16, so it cannot directly prove row 138.
The radius estimate loses precision for small shifts. Test a direct
coefficient bound on the remaining sum.

### Study 52. Bound the tail one coefficient at a time

[The new bound](../tools/v9/SHIFTED_WZ.md#tighten-the-remainder)
uses an extra update of F and a telescoping estimate for the rest.
All 162 intervals enclosed the same references. Integer decimal
precision improved by 5 to 14 places. The proof count is unchanged.
A new kernel is needed to change the geometric ratio for row 138.

### Study 53. Transfer the cubic fit to a second starting function

[Row 131](../tools/v9/SHIFTED_WZ.md#a-second-starting-function) passed
after transfer of the fitting algorithm from row 140. Both starting
functions come from Hou and Sun. The two proofs use different steps and
boundary checks. The other 154 bundle entries stayed unchanged. All
ten altered cases failed. The 19 bundle tests and 162 higher order
checks passed. Replay now accepts 150 proofs on 135 rows. The other
20 rows remain numeric. There are 26 groups of proof steps.

### Study 54. Exclude one family for row 138

[The pole filter](../tools/v9/SHIFTED_WZ.md#why-a-direct-extension-fails-for-row-138)
tested 442 triples. The only candidate with rate 1/4 failed at the first
step. Its double pole coefficients sum to 3/2 instead of zero. A separate
argument excludes larger slopes in this family. Row 140 survived as a
positive control. A nonconstant numerator could change the pole test.

### Study 55. Test whether changing the numerator can help

[The offset counts](../tools/v9/SHIFTED_WZ.md#can-a-polynomial-numerator-repair-row-138)
exclude all 180 tested shifts for row 138 and admit shift one for row
140. A separate argument excludes every fixed positive shift for the
same factorials with a polynomial numerator. It is unnecessary to fit
larger numerator degrees in that family. Future searches should apply
this filter before polynomial fitting.

Validation after Study 55 covered all 108 workspace library tests,
19 bundle tests, workspace Clippy with warnings denied, Rust formatting
and V9 Python lint. All passed. The full integration suite was not run.

### Study 56. Replace root ranking with a necessary polynomial test

[The moment filter](../tools/v9/MOMENT_FILTER.md) clears the universal
denominator of a beta moment weight. A degree test reduced 2,962 shape
attempts to 877. Exact differences reduced this to 53. All five methods
returned the same 41 witnesses on 75 public inputs. Median CPU with
independent replay fell from 3,919.95 ms to 275.77 ms. This is a 14.21×
gain against fixed search and a 12.97× gain against root ranking.
It measures an algorithm change. It does not measure learned reuse.

### Study 57. Check the filter on a second public construction

[The 20 released diagnostics](../tools/v9/moment_transfer.json) gave 18
proofs at one attempt and 20 at 24 attempts with either root ranking or
the new filter. Both needed 22 attempts in total at full coverage.
The two failures at one attempt spent it on a disabled expansion.
The old protocol stays unchanged. These data are public regression cases.

### Study 58. Use the filter in direct search and angle refinement

The catalog now rejects impossible shapes before fitting. The new pruned
policy skips disabled expansions before applying a budget. All 371
monomial moment tests retained the source shape. A clean build produced
the same 150 proofs and 135 proved rows byte for byte. The direct phase
used 53 attempts instead of 2,511. No catalog evidence changed.

### Study 59. Reuse a boundary from a different parent

[Three shuffled orders](../tools/v9/boundary_reuse.json) gave the same
30 proofs on 43 public inputs. A fixed linear shape saved 16 of 39
calls to the general solver. Learned shapes saved 20. Median CPU was
2.20 s for each method. Most expensive failures remained.

### Study 60. Reject impossible rational boundaries

[Four rotations](../tools/v9/boundary_rank.json) compared the exact
rank test with full search. Median CPU including replay fell from
2212.13 to 258.98 ms. A fixed linear prediction took 246.03 ms.
Learned predictions took 251.29 ms. Only the rank test entered the
default solver. A clean rebuild matched the full catalog and proofs.
The parent removal driver now includes five refined angles. The full
library gave 35 proofs. Removing one parent left rows 34 and 106.
Removing the entire recurrence class left none. Five rows still have
a separate proof outside this test.

### Study 61. Transfer a binomial correction

[Three orders](../tools/v9/boundary_corrected.json) gave two, three and
two learned predictions. A fixed rule with the observed shape gave
four in each order. Each method proved 30 rows after fallback.
The [ordered pair test](../tools/v9/test_boundary.py) found eight
transfers across parents and no hints on eight same-parent pairs.
Both parents have the same integral shape. The [method and timings](../tools/v9/BOUNDARY.md)
do not establish a time gain from learning.

### Study 62. Generate boundaries of higher degree

The [reverse search](../tools/v9/reverse_boundary.json) generated 40
different term sequences from four corrected proofs. All 40 passed
independent replay. After the driver hid the construction, copying the
source degree gave zero direct predictions. Inferring it from the term
ratios gave 40. The general solver recovered all 40 as well. One
construction gives no extra credit toward the distinct formula target.

### Study 63. Remove the example and compare a fixed correction

[Four rotations](../tools/v9/boundary_controls.json) gave 40 direct
predictions with one example per direction and none without it.
The learned method took 510.87 ms against 862.25 ms for general search.
A fixed correction with the same degree estimate took 476.91 ms and
matched coverage. These runs include replay. The fixed method knew
the observed correction. The [test](../tools/v9/BOUNDARY.md#generate-a-series-and-hide-its-proof)
needs a different correction shape to test generality.

### Study 64. Infer the correction from the parent recurrence

[The recurrence](../tools/v9/BOUNDARY.md#derive-the-correction-without-an-example)
gave four direct corrections on the public catalog and 40 on generated
sequences with no example. Row 111 cancels the linear coefficient.
Using the correction degree as a minimum fixed the prediction.
General search took 1077.22 ms on generated inputs. Inference took
608.71 ms and the fixed shape took 598.64 ms. The half-power
substitution forces H(m)=2m+1 for every allowed parent. A search
for a second shape within this substitution cannot succeed.
Synthetic tests for degrees zero through six rejected seven altered
recurrences that matched all interpolation samples.

### Study 65. Recover two known inverse π series

[Rows 65 and 68](../tools/v9/INVERSE_PI.md) use products from
[Guillera, equations 37 and 36](https://arxiv.org/pdf/0904.0406#page=10).
The search inferred both linear weights and both cancellation factors
from 16 samples per product. Independent replay checks a polynomial
identity on 121 pairs. The proof note gives the convergence bounds
and both limits. Ten mutations failed. Exactly two catalog entries
changed. The new bundle has 152 proofs on 137 rows. Eighteen remain
numeric. The updated audit has 27 groups of steps and 22 repeated
groups. Both rows share one method. No priority claim follows.

### Study 66. Check two periodic sums

[Guillera's equations 34 and 33](https://arxiv.org/pdf/0904.0406#page=9)
supply the common product for rows 66 and 67. The first fit took
the two rates as inputs. Both proofs passed the independent 225-point
identity check. The [proof note](../tools/v9/INVERSE_PI.md#why-the-periodic-sum-is-constant)
uses a vertical growth bound and the value at k=1/2. The old positive
limit argument cannot justify these products. Both results were known.

### Study 67. Recover two rates without a target

A system of 25 equations in 18 coefficients left four free coefficients.
Copying the relation c=6a to the shifted weight left three. A determinant
gave z(4z−1)(8z+1) up to scale. The [two nonzero rates](../tools/v9/cube_rates.json)
recovered both proofs byte for byte. The independent replay accepted
154 proofs on 139 rows. Sixteen rows stayed numeric. The audit gave
28 groups of proof steps. The product and degree bounds came from
the published example. The run tests recovery inside this construction.

### Study 68. Transfer rate recovery to a rational weight

[Row 63](../tools/v9/INVERSE_PI.md#a-rational-weight-for-row-63)
uses Guillera's equation 40. A quadratic flux polynomial failed.
A cubic gave 30 unknowns on 49 samples. Transferring linear relations
between both pairs of coefficient blocks reduced seven free coefficients
to two. The roots were −9/16 and 27/16. Only the first rate converges.
Independent replay checked the identity on 324 pairs. The growth
bound uses two binomial sums. The same reduction retained both cube
rates. The catalog has 140 proved rows and 15 numeric rows. The
three latest proofs share the same periodicity argument.

### Study 69. Hide all five rates and test row 72

The [search](../tools/v9/cube_rates.json) now takes four products
without their rates and recovers the five saved proofs. A fresh catalog
and bundle matched byte for byte. The inverse π audit rejected 25
mutations. The third product also gave the divergent rate −4.
[Two exact determinant checks](../tools/v9/INVERSE_PI.md#independent-check-of-the-obstruction)
exclude every nonzero rate except 1/9 for the quarter product with
the specified linear weight and flux. This excludes the rate of
row 72 within those bounds. The row remains numeric.

### Study 70. Fit a modular curve for row 72

The [modular search](../tools/v9/MODULAR.md) uses a formal product
instead of a shift in the summand. For degrees 3 and 5 it recovered
monic curves from distinct leading orders. At the complementary
point the degree 5 curve has two candidate traces above two, 34
and 322. The degree 3 bound excludes 34. The higher trace gives
the required rate 1/81. The result is in Guillera's level 2 table.

### Study 71. Replay the curve and infer both weights

The independent verifier checked the Schwarzian identity by integer
polynomial division. It checked the complementary factorization and
the two derivatives at the selected branch. The online search then
received no target. It regenerated rows 68 and 72, including the
multipliers. The new catalog had 157 proofs on 141 rows. Removing
the first curve made the second proof fail. A change that preserved
both derivatives at the final point failed the global polynomial test.
The analytic justification remains in the proof note.

### Study 72. Transfer the curve check to two more signatures

The [three starting series](../tools/v9/MODULAR.md#transfer-to-two-other-parameters)
use one differential identity. The first version required complete
factorization into integer traces. It missed signature 2 at degree 7.
The revised verifier divides out the proposed quadratic factors and
checks that the remaining monic polynomial has nonnegative coefficients.
For positive X this proves the remaining factor cannot vanish.
The new run recovered independent methods for rows 65 and 67.
The catalog now has 159 proofs on 141 rows. The modular audit rejected
20 mutations. The method audit checked 14 removals and computed
coverage for all 16,384 subsets. It has 29 groups of steps, 24 repeated.

### Study 73. Replay results outside the catalog

The [isolated run](../tools/v9/modular_reverse.json) generated six
statements before reading the public answers. All six passed replay
against [separate statements](../tools/v9/modular_goals.json) and
[proofs](../tools/v9/modular_proofs.json). Four match the catalog.
The two other rates, 1/64 and 4/125, appear in Guillera's
[level 4](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=14)
and [level 3](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=17)
tables. The generated examples use one common rule. They receive
no independent family or novelty credit. The suite passed 120 Rust
library tests, 28 bundle tests and the boundary transfer test.

### Study 74. Remove the lower curve and derive an independent bound

[Eight rotations on three higher degrees](../tools/v9/modular_transfer.json)
gave no proofs without a bound. A saved proof, reconstruction and a
[direct inequality](../tools/v9/MODULAR.md#a-lower-bound-without-a-parent-curve)
each restored all three. Median CPU including replay was 657.55,
660.36 and 589.05 ms respectively. The ranges overlap. The test
gives no clear speed advantage to saved proofs. The inequality
also applies when no earlier integer trace is available.

### Study 75. Keep the quadratic trace

The former integer search dropped three curves with a remaining
factor of degree four. [Exact quadratic arithmetic](../tools/v9/MODULAR.md#a-quadratic-equation-for-the-trace)
recovered all three. The verifier replayed each result and rejected
24 mutations. Independent interval checks agreed within 10⁻⁵⁰.
[Earlier tables](../tools/v9/MODULAR.md#earlier-formulas) cover all
three. These cases add no catalog rows or separate proof methods.
All 122 Rust library tests, 28 replay tests and the boundary test passed.

### Study 76. Exclude extra roots on larger curves

All six [larger curves](../tools/v9/MODULAR.md#larger-curves) fit.
A bound and a polynomial shift isolated three quadratic roots.
All three proofs passed separate replay and interval checks. All 24
mutations failed. The [source comparison](../tools/v9/modular_sources.py)
matched all six results from studies 75 and 76. The three misses
have one large integer trace and two cubic traces. The workspace
library tests passed, including a separate test of all six fits.
A package-only test could not link static OpenBLAS. The workspace
build supplies the required dependency features.

### Study 77. Extend integer root recovery

The [integer sieve](../tools/v9/MODULAR.md#large-integer-traces)
covered absolute values up to one million for six larger curves.
Without the logarithm bound the search solved zero. With the bound
it solved one. The recovered statement matches Ramanujan (1914),
equation 43. Replay rejected five altered proofs. Together the two
searches solved four of six larger curves. Both misses need cubic
roots. All results use one modular method.

### Study 78. Recover the two cubic traces

Removing double factors and solving for coefficients in the power
basis recovered both [cubic cases](../tools/v9/MODULAR.md#cubic-traces).
The larger one needs a sharper bound for log 2. Both passed independent
replay and interval checks. All 22 mutations failed. This completes
six of six larger curves with one proof method. The general formula
has a precedent. Priority for the exact forms remains open.

### Study 79. Use earlier rational statements at cubic endpoints

[Both targets](../tools/v9/MODULAR.md#transfer-from-integer-to-cubic-traces)
passed when the search could use all seven earlier proofs. Empty,
reduced and damaged libraries each gave 0/2. Separate replay
rejected six changed parents. The direct bound also gives 2/2.
This is a second route to the same statements within one method.

### Study 80. Choose a root method after one fit

[One search](../tools/v9/MODULAR.md#one-search-for-all-three-root-types)
recovered 15/15 previously replayed statements from 24 inputs.
No two had the same signature and minimal polynomial of the trace.
Nine formal fits failed. Every success used a prime degree that
shares no prime factor with K. This pattern suggests a search
filter. A finite fit alone does not establish a theorem.

### Study 81. Infer when a curve fits

[Three shortest rules](../tools/v9/MODULAR.md#predict-finite-fits)
agreed on the original 24 cases. The next 18 failures eliminated
two rules. Prime degree coprime to K predicted all 15 outcomes on
the last batch. A fixed prime test tied. The six fits at degrees
17 and 19 have no proof credit. A single study includes all three
batches and the sweep over degrees.

### Study 82. Compare the learned filter with a fixed prime test

[Three rotations](../tools/v9/MODULAR.md#cost-of-the-fit-prediction)
gave all six finite fits for each policy. Median CPU was 11.153 s
for exhaustive fitting, 2.793 s for fixed prime degree and 4.308 s
for the learned pair. Both filters tried the same six inputs.
Their ranges overlap. This measures work on finite coefficient
fitting. It gives no proof speed or independent transfer credit.

The final workspace check passed 128 Rust library tests, Clippy
and formatting. The 28 bundle tests and boundary test passed.
The unified search replayed all 15 modular statements. Catalog
replay still accepted 159 proofs for 141 rows, with 14 numeric rows.

### Study 83. Verify all six larger fits

The [six cases](../tools/v9/MODULAR.md#degrees-17-and-19) required
two quadratic, three cubic and one quartic trace. Each passed replay
and interval checks. All 63 mutations failed. Two quadratic cases
matched earlier tables. The exact publication history of four forms
is open. The cases add no separate methods or catalog rows.
Replay took 5.05 to 11.03 CPU seconds per result. Fitting took
0.54 to 1.03. The full 15-case earlier search, the transfer test
and all 159 catalog proofs still passed. The workspace passed 129
Rust library tests, Clippy and 28 bundle tests.

### Study 84. Cross-check the polynomial arithmetic

[54 products and 162 divisions](../tools/v9/MODULAR.md#polynomial-replay-cost)
matched independent dictionary calculations. Four paired replays
gave 4.146 s median CPU before the array change and 2.713 s after.
This measures verifier cost on two cases. It gives no reuse credit.

### Study 85. Predict repeated factors from earlier proofs

The [training data and predictions](../tools/v9/trace_predictions.json)
contain 30 training pairs from 15 replayed statements. A search over
12,800 rules left one. It matched all 33 previously seen comparisons
and [all 63 fresh comparisons](../tools/v9/trace_results.json)
at degrees 23, 29 and 31. Fourteen fresh factors occurred twice.
The other 49 were absent. These are checked polynomial observations.
The six public larger curves informed the choice of hypothesis class.
No series proof or priority credit follows from the predictions.

### Study 86. Check the prediction and derive the rule

The [written proof](../tools/v9/TRACE_LAW.md) identifies the
multiplicity with a count of integral matrices. It uses classical
facts about modular functions. The Rust checker verified the finite
coefficient identities for 21 earlier curves and nine new curves.
All 63 fresh factor counts passed. Replay rejected 63 altered counts
and nine curve changes that preserve the entire complementary
polynomial. These checks do not establish a new inverse π series.
All 132 Rust library tests and Clippy passed.

### Study 87. Transfer a small proof to the global curve identity

A verified small curve and the finite coefficient test give an
[alternate analytic proof](../tools/v9/TRACE_LAW.md#reuse-one-small-proof-to-verify-a-larger-curve).
Median total CPU for six replays was 38.722 s direct, 0.845 s
with a saved proof and 0.941 s rebuilding it. All 36 mutations
failed. The 45.8× ratio measures two proof routes in one family.
Rebuilding versus loading gave 1.11× with overlapping ranges.
The suite passed 133 Rust library tests, Clippy, formatting, 28
bundle tests and the boundary test. The catalog remains at 159
proofs for 141 rows with 14 numeric rows.

### Study 88. Remove earlier factors before recovery

[All nine curves](../tools/v9/TRACE_LAW.md#from-repeated-factors-to-nine-series)
gave series proofs. The simple-root theorem and a derivative gcd
allowed a reducible factor and equations through degree six.
Direct and guided recovery agreed. The rational method took 62.896 s
and 17.930 s median CPU respectively. Replay rejected 111 changes.
Three examples match earlier tables, including Ramanujan (1914),
equation 44. The other six have no priority claim. These results
extend one proof method. They do not change the catalog.

### Study 89. Control the cost of rational arithmetic

[Integer remainders](../tools/v9/TRACE_LAW.md#cost-of-removing-earlier-factors)
recovered the nine saved statements with 234 ms median CPU direct,
135 ms trying every earlier factor and 149 ms using predictions.
The learned rule reduced tests from 63 to 14. It showed no clear
speed gain over the full library. The suite passed 135 Rust library
tests, Clippy, formatting, 28 replay tests and the boundary test.
The 159 catalog proofs and 21 earlier polynomial checks still passed.

### Study 90. Recover earlier statements from curve coefficients

[One Rust procedure](../tools/v9/TRACE_LAW.md#recover-all-nonseed-statements)
recovered all 27 public cases outside the three initial proofs.
Independent replay passed for all 27. Exact polynomial division
confirmed the three changes in equation degree. This test reused
fitted curves. It adds no formulas to the count.

### Study 91. Compare formulas with different trace equations

[The comparison](../tools/v9/TRACE_LAW.md#compare-statements-at-the-selected-root)
checks the root selected by each proof. All 1,596 pairs of 57
representations gave the expected results. The 27 duplicate pairs
leave 30 normalized series in one construction. Tests include
different extra factors, a shared negative root, altered weights,
a different signature and a root at the excluded endpoint.

### Study 92. Check overlap before selecting test groups

The [audit](../tools/v9/constructions.json) replayed 159 proofs.
The 29 paths use ten first operations. Each has at least one
exclusive row. Keeping all proofs of each row together joins the
ten operations into seven groups. The two largest contain 94 and
22 of the 141 proved rows. Splitting the catalog by method alone
would put some of the same goals on both sides. These public groups
receive no holdout credit. The workspace passed 136 Rust library
tests, Clippy and formatting checks.

### Study 93. Fit a common remainder for row 138

The [half-step product screen](../tools/v9/SHIFTED_WZ.md#test-products-with-half-steps)
retained seven products. Four admitted separate cubic fits at each of
nine steps. No common cubic rule worked. Degree six at 21 steps also
gave no common rule. The row 140 control caught an inexact intermediate
calculation. After correction it passed both grids. Each proper partial
fraction expansion was checked at the boundary. Try the additional
endpoint poles used by the control.

### Study 94. Vary the endpoint and compare surviving fits

[103 additional choices](../tools/v9/SHIFTED_WZ.md#extra-endpoint-factors)
for row 138 failed by the twelfth step. Of 16 row 140 controls, three
survived. The search recovered the original endpoint and two other
fits. [Exact rational differences](../tools/v9/SHIFTED_WZ.md#three-endpoint-choices-give-the-same-remainder-sum)
show that both representatives preserve the original sum. The check
rejected two changed ratios. This is a symbolic check outside the
trusted verifier. No new formula or independent method receives credit.

### Study 95. Detect exact differences in Rust

[Independent replay](../tools/v9/SHIFTED_WZ.md#replay-a-change-to-the-remainder)
accepted both fitted changes to the row 140 remainder. It rejected all
170 mutations. Reverse generation and elimination agreed in all 18
basis directions at shift 2/3. No formula receives extra credit.
Test transfer to the second shifted kernel with step two.

### Study 96. Transfer to a shift of two

[The same elimination](../tools/v9/SHIFTED_WZ.md#transfer-to-a-shift-of-two)
worked with the second factorial product. Ten changes required an
additional limit check at N=1. All 16 admissible basis tests passed.
This measures transfer between two related products. Integer division
can still fail after reducing the coefficients of a rational change.

### Study 97. Recover reduced corrections

[Integer left inverses](../tools/v9/SHIFTED_WZ.md#denominators-after-reducing-a-change)
give sufficient scales four and two. Rust checked all 48 columns
and rejected 58 invalid changes. A first attempted mutation had no
effect because its matrix row was zero. Two reduced inputs that
failed integer recovery now pass. A written argument removes the
N degree limit for the denominator result. The implementation retains
its size limits. All 139 workspace library tests, 28 replay tests,
Clippy and formatting passed. The catalog replay stayed at 159 proofs
on 141 rows. No independent theorem family receives credit.

### Study 98. Bound the omitted sum by positive differences

[Alternating bounds](../tools/v9/SHIFTED_WZ.md#alternating-bounds-for-the-omitted-sum)
improved the median width by six decimal places at fixed main term
counts. Taking factors from both products won all 162 comparisons.
All 34 mutations failed. The added corrections increased CPU time.
Test the choice of factors and compare cost at matched accuracy.

### Study 99. Choose a path and compare at matched accuracy

[Balanced paths](../tools/v9/SHIFTED_WZ.md#why-balanced-paths-minimize-the-bound)
gave the tightest prefix bounds in this class. Exact calculations on
1,276 paths agreed with the written argument. On five public shifts,
[median replay CPU](../tools/v9/SHIFTED_WZ.md#cost-at-matched-accuracy)
fell from 569 to 381 ms at 30 places and from 1,898 to 1,224 ms at
55 places. The best tested budgets were eight and sixteen. Calibration
time is excluded. Seek a uniform bound that requires no calibration.

### Study 100. Remove calibration for the shifted sum

[A single width bound](../tools/v9/SHIFTED_WZ.md#one-certificate-for-all-shifts-and-orders)
covers every positive shift and integer order ≥3. Rust replay accepted
115 targets and rejected 20 changes. The 13 higher targets had no
witness under the caps. A direct scan agreed on every selection.
All 135 stress intervals passed. The written rate 1/64 per main term
also uses about one correction per term. Compare direct prefix summation
at equal counts. Study numbers do not establish qualifying feedback rounds.

### Study 101. Compare a direct prefix with alternating corrections

[Direct summation](../tools/v9/SHIFTED_WZ.md#direct-prefix-control)
gave narrower intervals in 81 comparisons at the same counts. It took
longer at those counts. Choosing counts for the requested accuracy
cut median CPU from 3.193 s to 1.584 s at 100 places. The two
selectors initially used different objectives.

### Study 102. Reduce the cost of selecting counts

[Adjacent ratios](../tools/v9/SHIFTED_WZ.md#select-counts-by-adjacent-ratios)
reduced full width checks from 140,501 to 1,584. All 128 pairs
matched the full scan and passed replay. Median selection time fell
from 79.42 to 11.62 ms for the batch.

### Study 103. Control for different cost objectives

[Minimizing total steps](../tools/v9/SHIFTED_WZ.md#compare-the-same-objective)
on both sides still favored the direct prefix at all 115 shared
targets. A written inequality explains why one fewer direct term
already suffices at fixed N. This comparison concerns uniform
certificates. Priority has not been established.

### Study 104. Extend harmonic sums to negative arguments

[The real hyperbolic substitution](../tools/v9/HARMONIC.md#negative-arguments)
reduced rows 146 and 151 to rational dilogarithm identities. Both
passed source-bound replay. The batch tested 34 normalized goals,
accepted 12 and rejected 60 mutations. The catalog now has 161 proofs
on 143 rows. Twelve remain numeric. The updated audit has 30 paths
and ten base operations. Priority for both specializations remains open.

### Study 105. Hide all three weights

[Reverse elimination](../tools/v9/hyperbolic_reverse.json) received
only the limit 16. After replay the two results matched rows 146 and
151 up to scaling. The family and target were selected in advance.
This public regression adds no discovery credit. The 145 workspace
library tests, 30 bundle tests, formatting and Clippy passed.

### Study 106. Transfer and reuse the dilogarithm library

[The parent from row 133](../tools/v9/HARMONIC.md#transfer-from-a-different-proof)
supplied two rule types and recovered row 146. Adding duplication
recovered both 146 and 151. Removing reflection lost both. Reusing a
reduced matrix across 66 arguments cut median CPU from 177.95 to
62.33 ms with the same two normalized outputs. These are public
recovery cases. The next gap is the higher weight in row 50.

### Study 107. Recover a higher harmonic weight

[Row 50](../tools/v9/HARMONIC.md#row-50) uses the argument from
row 146. Integration and three cancellation steps give the result.
The checker distinguishes 1/n² from 1/n in the frozen input.
Thirteen of 44 harmonic goals passed. All 65 changed inputs failed.
[Reverse search](../tools/v9/trilog_reverse.json) found one match
among 66 arguments with the weights hidden. The catalog now has
144 proved rows and 11 numeric rows. The 162 proofs use 31 paths.
Seven linked groups remain. Priority for row 50 remains open.

### Study 108. Infer an equation with a free parameter

[Six of 120 inputs](../tools/v9/harmonic_ode.json) gave equations.
Five use the same second-order form. One gives the binomial series.
Only the half shift in the second-order form passed the angle check.
The verifier rejected 24 changed coefficients and five wrong angle
reductions. All 960 exact coefficient comparisons passed.
[The derivation](../tools/v9/HARMONIC.md#one-equation-for-all-orders)
connects the known angle identity to row 50. This adds no catalog rows.
All 147 Rust library tests, 32 bundle tests and the isolation test
passed. Formatting, Clippy and the Python style checks passed.

### Study 109. Learn how an equation depends on the shift

[Two checked parents](../tools/v9/HARMONIC.md#transfer-to-other-shifts)
gave a linear law for four coefficients. Rust checked a polynomial
identity for all positive shifts. All eight coefficient changes and
one wrong exponent pair failed replay. The 100 fresh shifts matched
direct fitting. Median CPU fell from 69.554 to 30.2495 ms over eight
paired runs. This is a 2.30× gain in one family. The targets share a
construction. They add no independent groups.

### Study 110. Recover the weights of three open rows

[Two derivatives and one integral](../tools/v9/HARMONIC.md#two-derivatives-for-three-open-sums)
span the weights of rows 44, 56 and 144. Each fit used three terms.
All 291 later terms agreed. The pilot has no endpoint certificate.
All three rows remain numeric. The negative endpoint needs a quadratic
irrational argument. The positive endpoint gives the angle π/6.
The latest Rust run passed 148 library tests. Clippy and formatting passed.

### Study 111. Generate the difference of two open sums

[The square search](../tools/v9/HARMONIC.md#a-square-at-a-quadratic-argument)
used no source weights. The first attempt omitted a logarithm and
found nothing. After correction one of 64 inputs passed the argument
test. All three dilogarithm rules were necessary in this library.
Rust checked the difference of rows 44 and 56 against both inputs.
It rejected seven changes to the witness and five incorrect pair
tests. This result gave no individual row credit.

### Study 112. Add harmonic terms to a checked pair

[Two-index cancellation](../tools/v9/WZ.md#harmonic-corrections)
gave two directions from row 2. A missing factor in the first checker
caused both to fail. Restoring it gave two independent row proofs.
[Reverse recovery](../tools/v9/harmonic_lift.json) used no target
weights. The second direction gave row 56 up to scale. Combining both
gave row 44. All 24 changed coefficients failed replay. The forward
search accepted 15 of 47 harmonic goals and rejected 75 mutations.

The bundle has 164 proofs on 146 rows. Nine remain numeric. The audit
found 32 paths, 26 repeated paths and seven linked groups. Chu's 2020
equations (1.1) and (1.2) imply both results. See the proof notes for
the conversion. The 150 Rust library tests, 34 bundle tests, formatting,
Clippy and Python style checks passed.

### Study 113. Recover row 144 with a cubic correction

The first search with only an alternating zeta value gave no witness.
A wider pilot with 147 coefficients suggested a smaller set of 97.
The [Rust search](../tools/v9/WZ.md#cubic-corrections-and-row-144)
uses 169 interior points and 18 points per axis. The checker verifies
the polynomial identity symbolically. The [new boundary relation](../tools/v9/WZ.md#evaluate-the-alternating-boundary)
comes from splitting an integral at one half. The word counts agree
at all 15 tested weights. Each altered path failed.

With this relation disabled, reverse search returned no replayed
direction. With it enabled, [one direction](../tools/v9/harmonic_cubic.json)
gave row 144 after scaling by 11/9. The verifier rejected all 76
single coefficient changes. It also rejected a change that vanishes
on both axes. Sun proposed the formula in equation (3.15). Chu proved
it in 2021. See the proof notes for the sources. Proof priority is open.

Forward search checked 48 harmonic goals and accepted 16. All 80
mutations failed. The bundle has 165 proofs on 147 rows. Eight remain
numeric. The audit gives 33 paths, 26 repeated paths and seven groups.
The 152 Rust library tests, 36 replay tests, isolation test, Clippy,
formatting and Python style checks passed.


The first workspace run passed 281 tests with one ignored test before
the documentation step failed to load the prover crate. Builds overlapped
during that run. A separate workspace documentation run passed.
After the cubic changes the test rerun passed 281 tests with one
ignored. It excluded the slow synthesis test that passed in the first
run. The catalog index and the replayed bundle agree on all 155 rows.

### Study 114. Transfer the allowed terms from row 144

[The comparison](../tools/v9/order_transfer.json) covered correction
degrees 1, 2, 4 and 5. The full search took 652.35 ms median CPU.
Keeping every observed limit lost both outputs at degrees 4 and 5.
Allowing growth at saturated limits recovered all eight outputs in
389.38 ms. At the 500 ms cutoff the counts were 6, 4 and 8 in each
of six runs. The budget was chosen after pilot timing. These are
public engineering tests within one construction.

### Study 115. Recover an identity across all orders

[Two checked proofs](../tools/v9/order_generator.json) at degrees 1
and 2 identified six coefficients in a proposed generating function.
An exact polynomial identity checks the pair. The proof notes give the
analytic argument. Degrees 3, 4 and 5 matched direct fitting. All 200
finite product checks agreed. Fifteen deliberate changes failed.
[Akhilesh, equations (133) and (134)](https://arxiv.org/pdf/1912.05204#page=33)
gives the same series and generating function. This is a recovery test.

### Study 116. Use both parameters in the factorial pair

The [index shift](../tools/v9/ORDER_TRANSFER.md#shift-the-second-index)
recovered the other five fitted outputs by taking the smallest shift
degree. Allowing higher derivatives gave six more series. All eleven
passed separate symbolic replay and all 22 changes failed. Their
coefficient vectors have full row rank within each degree. They share
a construction and add no catalog or independent family credit.

### Study 117. Compare fitting and proof reuse on the same outputs

[Six paired batches](../tools/v9/ORDER_TRANSFER.md) gave the same
six goals per method. Median CPU was 715.46 ms for full fitting,
266.68 ms with learned limits and 30.90 ms for two product rules.
Each time includes independent replay. Under the 500 ms cutoff the
three methods completed 0, 6 and 6 batches. The first run overlapped
a build and gave a factor of 18.31. The repeat gave 23.15. This gain
is local to two related proof rules. The comparison excludes the cost
of discovering the original parents. The checker now updates dense
coefficient arrays in place. A separate sparse implementation agreed
on the valid and invalid test polynomials at degrees 1 to 31.

[Offline replay](../tools/v9/replay_orders.py) checks 36 saved witnesses,
including repeated controls, and one parameter law. The first independent
coefficient calculation omitted the factor 1/2 in m/(2m−h). It failed
at m = 1. After correction all 256 direct checks agreed. The 155 library
tests, 36 bundle tests, isolation test, workspace documentation checks,
Clippy, formatting and Python style checks passed.

### Study 118. Shift three checked pairs

[The search and checker](../tools/v9/PAIR_TRANSFER.md) expanded three
pairs through degree eight. All 27 groups passed replay. Direct finite
products agreed in 1,080 checks. The 75 columns include 15 unshifted
controls. Two give the same normalized sum. The other 74 vectors have
rank 74 with separate sign and order. This is a count of formal vectors.
It gives no independent theorem count.

### Study 119. Detect overlap and recover catalog weights

All eleven prior shifts matched the positive factorial pair. Two low
orders gave h=x/2 and t=x²/4 for the product pair. Exact cancellation
then gave the split family at every order. The two factorial pairs
fall outside this product test. All five earlier split sums matched
combinations of columns.

[The controlled comparison](../tools/v9/PAIR_TRANSFER.md#which-catalog-sums-need-the-shift)
covered 5 of 10 public targets with no shift and 8 with the shift.
Rows 32, 42 and 56 required the shift in this comparison. Rust recovered
the weights and checked the eight proofs against the frozen entries.
Rows 44 and 144 fell outside the span. They have other proofs.
The counts in the main bundle stay fixed. All 157 library tests,
36 bundle tests, the isolation test and eight changes in the combination
test passed. Clippy, formatting and Python lint passed.

### Study 120. Explain the two failures

[A search for short linear tests](../tools/v9/PAIR_TRANSFER.md#why-the-two-misses-persist)
found a one-term test for row 44 and a three-term test for row 144.
The latter extends to every degree from three up by expanding the
product with only two harmonic symbols. All 42 available positive
columns in that range passed the exact check. The all-degree argument
is written. This only excludes formal combinations of the given pairs.
Next, use these tests to select a different correction before fitting.

### Study 121. Choose a method from the failed coefficient tests

[The routing test](../tools/v9/PAIR_TRANSFER.md#choose-a-proof-method)
compared three methods on the same ten public rows. Each passed replay
in all six orders. Median CPU after the build was 60.11 ms for direct
fitting, 68.34 ms for trying combinations first and 61.60 ms for
checking coefficients first. Both reuse methods called the harmonic
solver for two targets. The filter skipped both failed fits. The small
difference from direct fitting gives no reason to change the default.
The earlier run overlapped build checks and gave the same ranking.
The six focused Rust tests, formatting and workspace Clippy passed.

### Study 122. Share expansions within one batch

[The comparison](../tools/v9/PAIR_TRANSFER.md#reuse-an-expansion-within-one-batch)
kept complete independent replay. Sharing reduced median CPU from
79.80 to 79.21 ms on ten public targets. Direct fitting took 74.72 ms.
On 74 distinct derived vectors, sharing reduced median CPU from
1,141.41 to 644.96 ms across six paired runs. The same witnesses
passed in reverse input order for all 75 outputs including the repeat.
Keep sharing optional for related targets. It does not address the
independent evaluation gap.

### Study 123. Check overlap before freezing a split

[The dependency audit](../tools/v9/INDEPENDENCE.md) replayed the original
proofs and the alternative combinations. Seven groups fell to six with
the extra proof paths, five with the nested integral square check and
four with the shared dilogarithm rules. Including the common angle
calculation left groups of 145 and 2. All four earlier partitions failed
the strict check. The separate affine state audit replayed 30 proofs,
checked 480 predictions and rejected 90 mutations. Those ten labels
still use one method. No public group was frozen as an unseen test.

### Study 124. Learn a recurrence from pairs of integrals

[Odd shifts](../tools/v9/ODD.md) use three pairs of checked primitives.
Two pairs left the affine fit ambiguous. Three determined an incomplete
beta recurrence. The independent calculation replayed 276 cases including
228 outside the original shifts. A direct interval check agreed on each
case. Recombination matched 48 old weighted sums. All 158 library tests
passed. This is one construction. The recurrence has a published precedent.

### Study 125. Recover the constant at an omitted term

[The integer shift experiment](../tools/v9/ODD.md#integer-denominators-and-the-missing-term)
used exact coefficients from the terms before a zero denominator.
Six cases at j=2 gave a singular system. Four cases with varying j
determined a difference of harmonic numbers. The checker verifies
its initial value and increment. A separate calculation in a different
variable checked all 244 sums. Direct intervals also agreed. There were
110 positive shifts, 24 zero shifts and 110 negative shifts. All negative
shifts needed a nonzero correction. The correction follows by differentiating
the Hagen–Rothe identity. Priority for the full series remains open.

The original and regenerated proof files for both shift experiments had
identical hashes. Offline replay accepted all 520 cases. The external
checker rejected all 36 changes to parameters, rules and conclusions.
The catalog bundle and isolation tests passed. These are public tests.
Neither the parameter sweep nor each individual fit counts as an
independent feedback round.
The final workspace run passed 159 library tests. Clippy, Rust formatting,
Python lint and formatting, the two dependency tests and the local links
in the updated plan and experiment notes also passed.

### Study 126. Transfer an order of observations

[Protocol, queries and CPU](../tools/v9/SAMPLING.md#pilot-result).
Eight binomial inputs selected Total by a distance tie. On six public
targets it used 82 observations against 98 for Prefix. Lines used 64.
At the model size the three methods solved 2, 0 and 6 tasks respectively.
Five of twelve shuffled orders also solved all six at that limit.
All methods found the same proofs with a budget of 36 per task.
Lines took 44.96 ms against 36.61 for Total.

### Study 127. Freeze the choice before testing sharp bounds

[Protocol and results](../tools/v9/SAMPLING.md#transfer-to-optimization).
The six pilot tasks selected Lines. Both Lines and Total used 48
observations for eight fresh parameter sets. Both proved every bound
and its sharpness. The choice gave no gain over Total. The two proof
methods existed before the test. No independent group credit.

### Study 128. Detect an unnecessary denominator

[Derivation and stress test](../tools/v9/SAMPLING.md#a-rule-for-singular-inputs).
Six of 24 public quadratics left the normalized fit ambiguous even
after 36 queries. Detect a common factor in the input. Use three
points for an affine answer. Otherwise choose lines with no common
root. The new rule solved all 24 in 162 queries. Lines solved 18
in 360. The improvement includes six early stops on related examples.

### Study 129. Let proof decide when to stop

[Reports](../tools/v9/sample_sparse.json) and [CPU](../tools/v9/sample_sparse_cost.json).
Set free coefficients to zero after each increase in rank. Try the
existing proof method. Keep sampling after a failed proof. On the
same quadratic stress test this also solved all 24 in 162 queries.
The six pilot proofs took 50 queries against 64. All eight binomial
tasks still needed four each. Median CPU rose on all three batches.

### Study 130. Reuse the ranks of successful proofs

[Results and replay](../tools/v9/SAMPLING.md#learn-when-to-try-a-proof).
Prior proof ranks reduced attempts from 66 to 18 on 12 quadratic
inputs and from 210 to 36 on 18 state systems. Both early methods
returned the same proofs. Median CPU changed from 184.17 to 157.47 ms
and from 59.31 to 58.37 ms respectively. These timings exclude training.
Full rank missed six minima. All inputs are public development cases.
An unfamiliar rank could defeat a fixed schedule.

### Study 131. Remove simple training cases

[Public stress test](../tools/v9/SAMPLING.md#when-training-misses-a-useful-rank).
A training set with only rank eight missed six affine minima. Adding
rank four recovered them. Both the fallback and checking each rank
proved all 12 answers. Median CPU including training replay was
268.41 ms for the fallback and 177.68 ms for each rank. The latter
requires no training. Test reuse across batches before adopting a policy.

The workspace passed 164 library tests, Clippy and formatting. The
standalone discover test build could not link static OpenBLAS. The
workspace build supplied the dependency and ran all discover tests.
The boundary test, 36 catalog tests, five sampling tests and saved
proof audits passed. Catalog replay still accepts 165 proofs for 147
rows. The new tests reject altered tasks, bound variables, witnesses,
training choices, ranks and early stopping records.

### Study 132. Share training across 12 batches

[Trial and evidence](../tools/v9/SAMPLING.md#share-one-training-replay-across-batches).
All 144 public minima passed both proof checks. At 12 batches median
CPU was 2976.81 ms at every rank, 2961.10 ms with shared training and
2697.31 ms with fixed ranks. Shared training and fixed ranks made the
same choices. No stable break-even point appeared. Try transferring
the polynomial terms themselves.

### Study 133. Transfer the terms of a recurrence

[Protocol and evidence](../tools/v9/SUPPORT.md). Two earlier laws
selected six terms. This proved 12 of 18 public systems at six samples.
All four controls proved zero at that limit. The other six needed
the full model. The term method took 168 observations against 210
for checking each rank. Median CPU rose from 48.45 to 89.52 ms.
The next test works backwards from the terms to allowed inputs.

### Study 134. Generate inputs from the fitted terms

[Reverse generation](../tools/v9/SUPPORT.md#generate-inputs-from-the-six-terms).
Symbolic expansion gave nine maximal input patterns. One example per
pattern passed at six samples. All 67 distinct extensions by one
coefficient required the full fit. The search kept no fixed input
coefficients except zeros. These observations concern one construction.

### Study 135. Prove the boundary for arbitrary real coefficients

[Symbolic evidence](../tools/v9/SUPPORT.md#check-all-coefficient-values).
The existing L0 rule checked the three signed minors and the resulting
identity for nine maximal sets and 30 minimal exclusions. All 30
exclusions also have concrete witnesses. The exhaustive subset audit
found 2,488 patterns with guaranteed containment and 58,952 without
it. The 4,096 masks that force B to zero lie outside this experiment.
Changing the recurrence normalization can change the answer.

### Study 136. Substitute into verified symbolic laws

[Records and timing](../tools/v9/SUPPORT.md#reuse-the-symbolic-proofs).
All methods produced identical laws on 2,488 concrete inputs. Median
CPU was 7349.711 ms for fitting, 467.325 ms for one symbolic proof and
336.673 ms for nine specialized proofs. This compares reuse of existing
proofs. The ratio against fitting includes the effect of substitution.
Test whether skipping products with a zero factor explains the remaining
difference. These are instances of one construction.

### Study 137. Remove products with a known zero

[Counts and times](../tools/v9/SUPPORT.md#skip-zero-products).
One unrestricted law used 537,408 products. The restricted library
used 66,748. Checking active inputs first left 25,437 in each case.
Median CPU changed from 351.28 to 363.34 ms and from 328.32 to
326.40 ms. All concrete laws and parent choices matched. No stable
speed advantage from skipping zeros appeared in eight rotations.

The workspace passed 164 library tests. The final zero-product change
passed the focused sampling tests, Clippy, formatting and all nine
Python sampling tests. The proof boundary and 36 catalog tests passed.
The catalog still has 147 proved rows, eight numeric rows and 165 proofs.
The nine sampling tests include 96 deliberate changes to symbolic
proofs or their goals. Independent replay rejected all 96.

### Study 138. Transfer through a weighted sum

[Proof and results](../tools/v9/WEIGHTED.md). On 90 three-entry
systems, predicted terms reduced observations from 4,410 to 1,705.
Direct composition used no child observations. Median CPU was 95.63 ms
for fitting, 66.90 for prediction and 49.55 for composition. Fitting
the 18 parents took another 16.03 ms. The verifier accepted all four
methods. Input links to earlier proofs were supplied. Next remove
those links and vary the hidden coordinate order.

### Study 139. Recover chains without parent links

[Graph and timing](../tools/v9/WEIGHTED.md#test-automatic-recovery).
All 270 shuffled systems of sizes three to five passed. Median CPU
was 1933.33 ms for full fitting, 795.79 for separate recovery and
642.63 with sharing. Shared recovery fitted 18 bases and replayed 430
nodes. Separate recovery fitted 270 bases and replayed 810 nodes.
Each added row still used only one hidden source.

### Study 140. Recover two hidden sources

[Coordinate changes](../tools/v9/WEIGHTED.md#two-hidden-sources).
A determinant-one integer transformation reduced 270 inputs to one
source. Another 90 had a changing direction and required a fresh fit.
All 360 proofs replayed. Median CPU was 201.16 ms including fallback
against 268.70 ms for full fitting. Try variable observation rows next.

### Study 141. Change the observation at each step

[Proof and timings](../tools/v9/WEIGHTED.md#variable-observations).
Calculating the hidden observation rows handled all 90 earlier misses
without fresh fitting. They took 73.23 ms with sharing against 118.77
for fresh fitting. All 360 laws matched the full fits. Sharing alone
saved little. All methods based on full minors can fail when the
observations depend on fewer state entries.

### Study 142. Prove the minimum order of an observation law

[Algorithm and controls](../tools/v9/WEIGHTED.md#find-the-shortest-recurrence).
The two baseline methods each found 16/56. The new search proved
56/56, including 40 systems with a hidden rank defect. A second
witness proves the lower bound through a nonzero determinant.
These are identities with a free parameter. Fixed parameter values
and the number of initial observations needed are separate questions.

### Study 143. Add a lower bound to a known recurrence

[Proofs and controls](../tools/v9/WEIGHTED.md#add-an-order-proof-to-earlier-laws).
All 270 target laws were minimal as identities. The determinant
witness required a point away from the origin in 198 cases. The
checker rejected a longer valid relation as evidence of minimality.
Fresh search took 1505.73 ms on median against 1371.77 ms with
the saved laws. The previous cost of generating the laws is separate.
Measure the verification cost of the determinant expansion next.

### Study 144. Skip terms that vanish during replay

[Replay evidence](../tools/v9/WEIGHTED.md#skip-exact-zeros-during-replay).
The independent reader drops a determinant term only after computing
its zero factor from the original system. Median replay CPU fell from
850.85 to 239.60 ms over six paired checks of 270 order proofs.
Both methods rejected nine invalid witness changes and a valid law
with a false minimum claim.

With the shorter replay, median end-to-end times were 911.74 ms
for fresh search and 813.60 ms for reuse. All witnesses matched.
The workspace passed 170 library tests, Clippy and Rust formatting.
The seven weighted tests, nine sampling tests, boundary test and
36 catalog tests passed. All five new saved proof sets passed replay.
The original catalog still has 147 proved rows and eight numeric rows.

### Studies 145–146. Parameter exceptions and a failed projection

[Method, controls and replay](../tools/v9/EXCEPTIONS.md).
The verifier confirmed 40 drops in 56 chains, 59 in 360 mixed systems
and 123 in 270 shuffled systems. These public groups overlap.
The first version gave a true identity that became 0 = 0 at a regular
parameter. Cancelling common factors fixed the output. The checker
now rejects that identity as a complete profile. All seven altered
proofs failed. At x = 0 the one-time test gave 108 false alarms on
mixed inputs and 198 on shuffled inputs. Next, test if a weighted
sum inherits the entire list of exceptional parameters.

### Study 147. Transfer a complete order classification

[Rule and measured times](../tools/v9/EXCEPTIONS.md#why-transfer-works).
The engine detected weighted sums in the original matrices. The link
weight predicts the new exceptional roots. All 270 profiles agreed
with direct elimination. Median CPU with independent replay fell from
2.607 to 1.998 seconds over six pairs. Next, prescribe the roots and
construct a system from a checked parent.

### Study 148. Design a prescribed order drop

[Requests and replay](../tools/v9/EXCEPTIONS.md#study-148-results).
All 42 constructed systems matched the requested weights and the
predicted orders at all real parameters. Fresh search recovered the
same 81 drops. Three invalid requests failed. No new group is claimed.
The workspace passed 171 library tests. A later two-package test
could not link static OpenBLAS. The workspace command passed all seven
weighted tests after the design change. Clippy and formatting passed.
The catalog replay still has 165 proofs covering 147 rows. All 36
catalog tests and eight profile tests passed.

### Feedback audit of studies 104–148

[Review table and commands](../tools/v9/FEEDBACK.md). Of 45 studies
we counted 41 feedback rounds. Four were cost or grouping controls.
The saved mixed proofs could not identify the method used in study
141. A fresh isolated run recovered the same laws for all 90 misses.
All ten harmonic checks matched their saved results after excluding
timing fields. The 35 later study records passed the combined runner.
The review adds no rounds of its own.

### Earlier V9 results by method

[Two previous proofs suggested six terms](../tools/v9/SUPPORT.md).
[The verifier checked nine general identities and 30 exclusions](../tools/v9/SUPPORT.md#check-all-coefficient-values).
The six terms cover every coefficient choice in 2,488 of 61,440 input
patterns for one way to write a recurrence.

[The binomial experiment](../tools/v9/ODD.md) checked 276 odd shifts
and 244 integer shifts. Of the latter, 110 needed a nonzero correction.

[Shifting an index](../tools/v9/PAIR_TRANSFER.md) raised coverage from
5 to 8 of 10 compatible public rows. A single substitution recovers
the earlier split family at every order. No catalog rows were added.

[Earlier proof reuse](../tools/v9/ORDER_TRANSFER.md) cut median CPU from
715.46 to 30.90 ms for six outputs including replay. The 23.15× gain
applies to that family.

**Error bounds.** [A direct prefix](../tools/v9/SHIFTED_WZ.md#direct-prefix-control)
gives uniform error bounds for the Hurwitz zeta function at all positive
shifts and integer orders from three up. At 100 decimal places, 41 main
terms and 25 direct terms took 1.584 CPU seconds across three shifts.
The [alternating method](../tools/v9/SHIFTED_WZ.md#one-certificate-for-all-shifts-and-orders)
took 3.193 seconds. The direct method used fewer total steps on
[all 115 shared targets](../tools/v9/SHIFTED_WZ.md#compare-the-same-objective).
[The selector](../tools/v9/SHIFTED_WZ.md#select-counts-by-adjacent-ratios)
matched the full scan on 128 targets with 1,584 full checks instead
of 140,501. This is one construction. Priority is open.

**Discovery and reuse.** [One learned rule](../tools/v9/TRACE_LAW.md)
predicted all 63 fresh comparisons after 30 training pairs. Rust
checked the finite identities. A written proof uses modular function
theory. [Nine additional series](../tools/v9/TRACE_LAW.md#from-repeated-factors-to-nine-series)
passed replay. Three match earlier tables. All 30 normalized series
share a construction. [Reusing a small curve](../tools/v9/TRACE_LAW.md#replay-comparison)
cut CPU from 38.722 s to 0.845 s on six proofs. The learned rule
showed [no clear time gain](../tools/v9/TRACE_LAW.md#cost-of-removing-earlier-factors)
over trying all earlier factors.

**What counts.** [The extended audit](../tools/v9/INDEPENDENCE.md) reduces
seven public groups to four after shared proof steps. Keeping the same
angle calculation together leaves two groups. None supplies an unseen
test.

**Open problem.** [Row 138](../tools/v9/SHIFTED_WZ.md#test-products-with-half-steps)
remains numeric after seven failed product tests and 103 endpoint variants.
[Two alternative proofs for row 140](../tools/v9/SHIFTED_WZ.md#replay-a-change-to-the-remainder)
gave the same remainder sum. They receive no extra credit.

**Transfer.** [Reusing the rules from row 133](../tools/v9/HARMONIC.md#transfer-from-a-different-proof)
recovered row 146. Adding duplication recovered row 151 as well.
Reusing one reduced system cut median search and replay CPU from
177.95 to 62.33 ms over 66 rational arguments.

[Two earlier equations](../tools/v9/HARMONIC.md#transfer-to-other-shifts)
predicted all 100 fresh shifts. Median CPU fell from 69.55 to 30.25 ms.
The verifier checked the law for all positive shifts.

**What failed.** [Fixed limits from row 144](../tools/v9/ORDER_TRANSFER.md#learn-which-terms-to-keep)
missed four of eight outputs. Letting the limits grow where the earlier
proof had reached the maximum recovered all eight.

**Why two targets failed.** [Short coefficient tests](../tools/v9/PAIR_TRANSFER.md#why-the-two-misses-persist)
exclude rows 44 and 144 from these combinations. The rule for row 144
holds on all 42 tested columns and has a written proof for higher orders.
Both rows already have separate proofs.

**Method selection.** [All three methods](../tools/v9/PAIR_TRANSFER.md#choose-a-proof-method)
proved the same ten public rows. Direct fitting took 60.11 ms.
Trying combinations took 68.34 ms. Skipping two failed fits cut this
to 61.60 ms. Keep direct fitting as the default.

[Sharing expansions](../tools/v9/PAIR_TRANSFER.md#reuse-an-expansion-within-one-batch)
gave little benefit on ten public targets. On 74 related outputs it cut
median CPU from 1,141.41 to 644.96 ms with the same proofs and replay.

**Cost of reuse.** [Sharing training across 12 batches](../tools/v9/SAMPLING.md#share-one-training-replay-across-batches)
gave no stable speed gain. The fixed rule proved the same 144 minima
in 2.70 seconds against 2.96 with training. [Substitution](../tools/v9/SUPPORT.md#reuse-the-symbolic-proofs)
took 0.34 seconds on 2,488 concrete cases against 7.35 for fitting
and 0.47 with one unrestricted proof. [Skipping zero products](../tools/v9/SUPPORT.md#skip-zero-products)
gave no clear speed gain. The smaller gap varied across runs.

**Larger systems.** [Weighted sums](../tools/v9/WEIGHTED.md) passed 90
three-entry systems. Earlier proofs cut child samples from 4,410 to
1,705. [Automatic recovery](../tools/v9/WEIGHTED.md#test-automatic-recovery)
found 270 shuffled chains up to five entries. Sharing cut base fits
from 270 to 18. [Changing observation rows](../tools/v9/WEIGHTED.md#variable-observations)
handled the 90 inputs that had needed a fresh fit.

[Skipping exact zeros in the determinant](../tools/v9/WEIGHTED.md#skip-exact-zeros-during-replay)
cut median replay CPU from 851 to 240 ms for 270 proofs. With replay,
fresh search took 912 ms and reuse took 814 ms.

### Feedback audit of studies 93–103

The [runner](../tools/v9/audit_feedback.py) checks the public reports
in temporary folders. Three factorial reports and two correction files
matched. All 170 invalid changes failed. The three cancellation tests
passed. All ten tail reports and proof files matched after removing
timing fields. Study 103 is a control. This adds ten qualifying rounds
for a running count of 51. No separate family or test group is claimed.

### Feedback audit of studies 70–92

[Modular checks](../tools/v9/check_modular_feedback.py) recovered all
15 earlier statements from 24 inputs. The last batch gave six fits
on 15 inputs. [Trace checks](../tools/v9/check_trace_feedback.py)
matched 63 fresh comparisons and all 27 recovered series. All 1596
pair tests matched. Separate replay checked six larger curves and
nine later proofs. We excluded a repeated catalog check, two cost
or arithmetic controls and a grouping review. The running count is
70 qualifying rounds. No speed or priority claim follows from this audit.

### Feedback audit of studies 1–69

[Review and commands](../tools/v9/FEEDBACK.md). The combined review
of 148 studies counts 129 rounds. It excludes 17 controls and defers
two claims. We ran all readers in batches. A single combined run is
next. The 16 long-window matrices regenerated without changing limits.
The beta and path reports matched. A fresh catalog matched the index.
The earlier general launcher now restricts each search process to its
own temporary folder, binary and required system files.

The first pilot comparison failed. Failure feedback recovered 37
instead of 36. Mixed feedback recovered 57 instead of 55. We kept
the original tests for both earlier counts using archived trial
records. Both additional mixed successes had a root beyond 128.
The new exact search solved the same shape on both. Failure feedback
gained one. No test inputs changed. Restart and fresh runs agreed.
This is a historical comparison. It creates no extra feedback round.

### Study 149. Compare paths across different binomial products

[Audit, scope and controls](../tools/v9/PRODUCT_GROUPS.md).
All 165 proofs passed. Of 33 paths, 26 repeat and seven span different
products. Removing one row leaves an example on the same path for 140
rows. Removing its whole product group leaves 69. The stricter parent
test leaves 48. Five synthetic tests passed. Seven open rows have no
proved row with the same product. Next, infer products from anonymous
term ratios and verify the decomposition.

### Combined audit of the first 148 studies

The [combined runner](../tools/v9/audit_feedback.py) completed all
37 checks with four workers. It confirmed the manual tally of 129
qualifying changes, 17 controls or baselines and two deferred cases.
The runner checks the evidence and the dependency links. The judgement
about which changes qualify is manual. No new round is counted here.
The public cases do not measure independent transfer.

### Studies 150–151. Recover products from anonymous term ratios

[Evidence, proof and commands](../tools/v9/PRODUCT_GROUPS.md#studies-150151-recover-a-product-from-the-term-ratio).
The pilot solved 44 of 99 rational-weight cases. Normalization at a
regular point recovered all 55 misses. A fixed scan then failed on
a shifted factor. A telescoping argument gives a majority rule for
bounded degree. This passed a control with 12 misleading radii and
kept an unsupported fifth-denominator factor unknown. All 99 ratio
proofs passed. Nine corruptions failed. None of these proofs gives
an infinite sum. The 56 harmonic rows need a different input form.

### Studies 152–153. Recover products from two-step recurrences

[Derivation, costs and replay](../tools/v9/PRODUCT_GROUPS.md#studies-152153-recover-a-product-from-harmonic-weights).
Elimination gave the same coefficients in two coordinate systems
on 56 harmonic rows. Interpolation missed six weights of degree 8
to 11. Matching shifted factors recovered all 56 and all 99 rational
cases. The independent source check accepted all 155 identities and
rejected six damaged inputs. No sum changed evidence level.

### Study 154. Check the first 100 decimal places of the open sums

[Bounds and counts](../tools/v9/PRODUCT_GROUPS.md#study-154-bound-the-open-sums-and-the-proposed-constants-separately).
The recovered ratios gave exact geometric bounds with 105 to 433
terms. An independent Euler series put all eight targets in the same
decimal cells. Four damaged inputs failed. A change to the target alone
passed the sum check and failed the comparison. No equality was proved.

### Study 155. Recover two sums from one signed identity

[Derivation and replay conditions](../tools/v9/SHIFTED_WZ.md#study-155-a-signed-recurrence-for-reciprocal-squares).
A double pole suggested by the alternating sum for Catalan's constant
gave a rule for all positive real shifts. Search fitted the rational
multiplier and recovered the weights for rows 129 and 132. At the
half shift the two signs give π²/2 and four times Catalan's constant.
Only these two records changed in the rebuilt bundle. The verifier
accepted 167 proofs on 149 rows. The four shifted proofs rejected
20 changes. All 38 bundle tests passed. All 175 Rust library tests
passed. The two rows add one shared path. There are now 34 paths,
27 repeated and seven across products. The number of public groups
under the strict angle test stays at two. No priority claim.

### Study 156. Exclude one double-pole construction for row 137

[Argument and limits](../tools/v9/SHIFTED_WZ.md#study-156-which-products-can-this-recurrence-reach).
A factorial representation fixes the length of the denominator.
Row 137 requires that length parameter to be three and at least four.
Of 99 rational rows, 66 were outside the test, 28 failed and five
passed the initial conditions. A residue rejected row 112. Two more
rows required a different target. Both signs from study 155 survived.
Try a different pole structure for the six remaining numeric rows.

### Studies 157–158. Test two sets of poles and a polynomial correction

[Settings, failures and commands](../tools/v9/SHIFTED_WZ.md#studies-157158-separate-integer-and-half-integer-poles).
The initial test omitted the final factor of the alternating control.
Adding a free endpoint recovered both signs. The finite sum test
left just the verified form in each control. All 34 matches for row
137 failed the residue test. With cubic corrections, 31 failed at
the first or second prefix. Three had no common nonzero solution in
ten prefixes. Row 137 stays numeric.

### Studies 159–160. Two paths to Catalan's constant

[Source, proof and checks](../tools/v9/DOUGALL.md). Direct subtraction
of the quarter shifts kept the wrong rate. Guillera's Example 50
suggested a different start and slopes. The printed parameters do
not all agree. The Rust fit recovered two independent differences
from that start and inferred the weights of row 137. The parameter
identity holds at all nonnegative shifts. A separate product
calculation checked 1,920 finite rectangles. All 26 coefficient
changes failed. The full replay accepted 168 proofs on 150 rows.
Only row 137 changed. All 40 replay tests and 176 Rust library tests
passed. This formula has a published precedent.

### Study 161. Transfer a Dougall path from Catalan's constant to log 2

[Proof, controls and timings](../tools/v9/DOUGALL.md#study-161-reuse-the-first-path-for-a-logarithm).
The first cleared identity permits independent parameters a,c. A
different starting point gave the alternating harmonic series.
Search inferred a quadratic second path and recovered both weights
of row 130. The rebuilt bundle changed only that row. Replay accepted
169 proofs on 151 rows. All 40 bundle tests and 177 Rust library
tests passed. The two cases share a path across products. Shared
search returned the same proofs and cut median time including replay
by 26% to 27% in both orders. The 3,840 exact finite checks include
the two catalog boundaries. Priority for row 130 remains unassessed.

### Study 162. Test the common scale before fitting a proof

[Derivation and reproduction](../tools/v9/DOUGALL.md#study-162-reject-incompatible-factorial-ratios-before-fitting).
The search matched 40 rates on 35 of 99 rational rows. Removing
equally spaced factor groups left 29 choices on 26 rows. The grid
check agreed in every case. Both proved controls survived. Row 87
missed the rate. Rows 115, 136 and 138 missed the offsets. Further
fits with these four factorial groups and slopes cannot solve them.

### Study 163. Screen three factorials on each side

[Proof and records](../tools/v9/DOUGALL.md#study-163-allow-three-rising-factorials-on-each-side).
The exponent of prime p in a pure factorial rate must be divisible
by p. This ruled out 64 of 99 rational cases, including row 87.
The bounded search matched the rate on 35 rows and the offsets on
31. Independent grid enumeration agreed. Each of rows 136 and 138
had one pair of slope lists. Row 115 had none. No sum changed level.

### Study 164. Select shifts from the limiting ratio

The [direction search](../tools/v9/DOUGALL.md#study-164-fit-the-direction)
reuses two proved starting sums. It fits two polynomials on 25 points.
Replay checks the full identity, both remainders and the source ratio.
This permits unequal shifts among the three factors.

### Study 165. Replay both starts on public ratios

[Results and checks](../tools/v9/DOUGALL.md#study-165-try-both-starts).
Five of 58 trials passed. Row 115 moved from numeric to proved.
Rows 132 and 134 gained second proofs. Rows 130 and 137 passed again.
The other 53 trials gave no proof. Direct checks covered 960 finite sums.
Eight damaged inputs failed. All 180 Rust library tests and 41 bundle
tests passed. Row 134 joins two previously separate groups. The main
partition now has six groups. The strict partition still has two.

### Study 166. Reverse the shift search

[Method and examples](../tools/v9/DOUGALL.md#study-166-generate-series-from-the-two-starts).
Ten of 16 directions produced distinct rational ratios. Replay checked
the ten sums and ten products. Forward search recovered all ten.
Five match the public catalog. Four of the other five have no matching
product and rate in its 99 rational rows. The fifth has an elementary
logarithm proof. All share a construction. No novelty credit.

### Study 167. Explain the six misses

[Symbolic calculation](../tools/v9/DOUGALL.md#study-167-explain-six-failed-directions).
Four rates tend to −1. Two fits require rational functions. One has
a pole at the starting index. One has a pole between two indices.

### Study 168. Recover the regular rational case

[Extended fit](../tools/v9/DOUGALL.md#study-168-fit-a-common-denominator).
One more sum for log 2 passed. The first term is 11/15. The other
15 outcomes stayed fixed. The first product fit exceeded the degree
cap. Earlier cancellation recovered the product within the same cap.
All 155 public products passed fresh recovery and independent replay.
Direct tests checked 192 finite sums. Two altered certificates failed.

### Study 169. Check slow convergence and exclude repeats

[Decay proof and comparison](../tools/v9/DOUGALL.md#study-169-prove-decay-when-the-ratio-tends-to-1).
The second coefficient of the ratio gave a sufficient bound for
all four slow cases. Replay checked 768 finite sums. All four cases
reproduce the defining series or the starting series term by term.
No additional discovery credit. One direction has a pole at zero.

### Study 170. Exclude rational boundary corrections

[Scope and calculation](../tools/v9/DOUGALL.md#study-170-compare-rational-boundary-corrections).
Compared six generated sums with 99 public rational rows. Different
products or rates excluded 592 pairs. A single integer pole excluded
two more. This checked screen says nothing about other transformations
or literature priority. All 183 Rust library tests and 41 proof bundle
tests passed. The workspace passed Clippy and the format check.

### Study 171. Compare geometric sums at a common rate

[Method and tests](../tools/v9/BOUNDARY.md#study-171-compare-combinations-at-one-geometric-rate).
Rust checked 24 normalized weights at 14 rates. Seven relations passed.
Every relation used only two weights. None involved the generated
log 2 case. Four damaged inputs failed. A separate regression required
two source weights and a constant correction of −6.

### Study 172. Force two sources and a nonzero boundary

[Inputs and method](../tools/v9/BOUNDARY.md#study-172-require-two-parents-and-a-nonzero-endpoint).
All 18 generated relations matched the expected coefficients and
constant corrections. An extra pole raised the rank of all 18 paired
controls to three. Independent replay accepted 108 weight reductions.
These are constructed controls. No new theorem family counted.

### Study 173. Group consecutive terms

[Calculation and audit](../tools/v9/BOUNDARY.md#study-173-group-consecutive-terms-at-different-rates).
On 24 normalized weights the search found seven relations at stride
one, 11 with pairs and 13 with groups of up to four. Larger tested
limits added none. Independent replay and 1,375 direct blocks agreed.
Four damaged inputs failed. Pairing row 13 gives the generated log 2
series with first term 5/8. Exclude this repeat.

### Study 174. Test all positive grouping strides

[Derivation and results](../tools/v9/BOUNDARY.md#study-174-exclude-grouping-at-any-positive-integer-stride).
On five generated sums and 99 rational rows, the verifier excluded
445 pairs by factor orders, 41 by absolute rates and nine by a pole.
This covers grouping with a rational boundary correction. It leaves
other transformations and prior publication open.

### Study 175. Find a published Catalan series

[Review and sources](../tools/v9/DOUGALL.md#study-175-check-publication-history-after-grouping).
Trial 5 matches equation 23 of Hessami Pilehrood and Hessami Pilehrood
(2010). Both forms passed the same proof. Direct binomial coefficients
matched 64 steps. Four publication histories remain open. The search
did not obtain the full Chu and Zhang paper.

### Study 176. Reduce the central binomial series to logarithms

[Proof and search](../tools/v9/CENTRAL.md). The first two terms and
the limiting ratio determine the two weights. Of 44 shuffled inputs,
trial 15 and row 82 passed. Six damaged inputs failed. Trial 15 has
a second proof. Row 82 reuses an existing calculation.

### Study 177. Classify cancellation of the square root

[Experiment and argument](../tools/v9/CENTRAL.md#study-177-reverse-the-logarithm-calculation).
On 1,259 inputs the power search found 12 rational square roots and
one irrational case. A denominator argument singles out t = 1/2
in this model. The general proof is written by hand. Rust replays
the individual series. No new family or priority credit.

### Study 178. Apply the denominator test to larger inputs

[Paired timing](../tools/v9/CENTRAL.md#study-178-use-the-denominator-test-before-search).
On 3,762 fractions with denominators 65–128 the two methods returned
the same ten results and identical certificates in six paired runs.
Median CPU including replay fell from 864.518 to 76.526 ms. This is
an 11.30× reduction for one logarithm search with a human-derived filter.

### Study 179. Fit the trace recurrence from a verified example

[Rule and evaluation](../tools/v9/CENTRAL.md#study-179-fit-a-recurrence-and-verify-each-exclusion).
Using trial 15, search fitted two coefficients in a prescribed form.
On 2,784 rational inputs with denominators 129–160 the independent
checker accepted 2,778 exclusions and the six remaining proofs. Four
mutations failed. Median CPU fell from 700.346 to 394.116 ms in four
paired runs. The rule form and the denominator argument came from
the design. This measures reuse within the same construction.

### Study 180. Test the trace filter on other quadratic numbers

[Public inputs and replay](../tools/v9/trace_pairs.py). Compare positive
powers through 32 for 1,405 pairs from six real quadratic fields. Direct
integer arithmetic found 263 matches. All survived. The rule excluded
676 pairs. Of 466 unknowns, 318 came from the equal-denominator group,
70 from distinct denominators with a common factor, 48 from multiplication
by a unit and 30 from opposite directions. A failed finite search gives
no negative proof. These are related controls with public inputs.

### Study 181. Check forced exponent ratios

[Proof and records](../tools/v9/TRACE_PAIRS.md#study-181-decide-the-remaining-powers).
Verified exclusions resolved all 466 previously unknown pairs.
The solver kept all 263 positive matches. It also found 18 matches
beyond the baseline scan. Five mutation checks passed.

### Study 182. Compare logarithm arguments at different inputs

[Search and controls](../tools/v9/TRACE_PAIRS.md#study-182-search-across-different-logarithm-inputs).
The decision procedure found 14 matches among 2,188 pairs. All
exponents were odd. The other 2,174 pairs have verified exclusions.

### Study 183. Recover the odd power rule

[Proof and limits](../tools/v9/TRACE_PAIRS.md#study-183-fit-a-rule-for-all-odd-powers).
Five pairs supplied the parameters for a fit in a prescribed form.
The checked recurrence explained the nine other matches. A written
converse explains why reduced powers must be odd in this domain.

### Study 184. Reverse the rule and recover its output

[Round trip](../tools/v9/TRACE_PAIRS.md#study-184-generate-pairs-and-recover-their-powers).
The old search recovered all 48 generated pairs from their quadratic
coordinates. The rule reproduced every proof. Six mutations failed.
All examples share a construction. The parameter list was supplied.

### Study 185. Compare bounded generation with direct search

[Bound and timing](../tools/v9/TRACE_PAIRS.md#study-185-bound-the-reverse-search).
A height bound replaced supplied parameters. Both methods found 23
matches among 11,552 pairs at limit 128. Direct search also supplied
11,529 verified exclusions. Listing matches took 918.862 ms versus
28.136 ms median CPU. The reverse method still needs a check for omissions.

### Study 186. Check a complete list of logarithm pairs

[Integer check and timings](../tools/v9/TRACE_PAIRS.md#study-186-check-that-no-match-is-missing).
The independent recurrence verified lists of 23, 188 and 1,025 pairs.
Four changes failed. At limit 128 the full checks took 1,439.819 ms
for direct search and 29.445 ms for generation. All examples share one rule.

### Study 187. Compare with Dickson polynomials

[Source and substitution](../tools/v9/TRACE_PAIRS.md#study-187-identify-the-polynomial-rule).
The algebraic rule is a known polynomial identity at parameter −1.
The source check gives no priority result for the combined series.

### Study 188. Exclude regrouping across catalog proof paths

[Audit](../tools/v9/PRODUCT_GROUPS.md#study-188-exclude-changes-of-index-and-rational-corrections).
On 96 proved rows, 8,392 of 9,120 directed comparisons have verified
exclusions. Fourteen repeated paths have separated examples. Empty
order lists account for 506 of the 728 unresolved directions.

### Study 189. Compare geometric rates

[Transfer test](../tools/v9/PRODUCT_GROUPS.md#study-189-transfer-the-denominator-test-to-geometric-rates).
The denominator code from study 181 resolved 392 of 506 directions
without binomial factors. All earlier exclusions survived. The change
required a human choice of input. This was a public comparison.

### Study 190. Compare grouped weights

[Proof and controls](../tools/v9/PRODUCT_GROUPS.md#study-190-compare-weights-at-a-common-geometric-rate).
Of 57 unordered pairs, 39 had independent columns and 18 had checked
links. Ten links needed grouping. Two damaged exclusions failed.
This resolves all comparisons without binomial factors in this test.

### Study 191. Bound the rational correction for matched products

[Proof and replay](../tools/v9/PRODUCT_GROUPS.md#study-191-bound-every-rational-correction-for-matched-products).
Trying strides up to four missed eight geometric controls. Computing
the signed strides from the denominators recovered them. All 57
controls agreed. The complete comparison on 96 proved rows gave
67 links, 4,493 exclusions and 59 groups. Seventeen of 19 repeated
paths have separated examples under this test. No family credit.

### Study 192. Try to reach the remaining numeric rows

[Exclusions](../tools/v9/PRODUCT_GROUPS.md#study-192-try-the-three-unproved-rows).
All 288 comparisons to proved rational rows and three mutual comparisons
failed the order or rate test. No proof status changed.

### Study 193. Remove all members of a tail group

[Sources and trials](../tools/v9/PRODUCT_GROUPS.md#study-193-remove-all-members-of-each-target-group).
A matching path exists elsewhere for 86 of 95 eligible rows. On 33
public representatives, past results raised first attempts from 3 to
11 successes, or 14 to 18 with structure. The exact difference filter
alone reached 26 with structure. All five remaining failures at 24
attempts included the correct shape.

### Study 194. Retry the angle proof inside each selected shape

[Refined search](../tools/v9/PRODUCT_GROUPS.md#study-194-retry-the-angle-fit-within-a-selected-shape).
The existing alternate angle fits recovered all five failures.
At one shape, history improved the filtered score from 31 to 33.
The gain came from two rows with the same binomial product.

### Study 195. Remove connected products

[Paired controls](../tools/v9/PRODUCT_GROUPS.md#study-195-remove-all-examples-connected-by-products).
Removing every connected product erased both gains. Structure returned
to 19 and filtered structure to 31 first-attempt successes out of 33.
These public results show reuse within related products only.

### Study 196. Reverse a moment proof

[Substitution and replay](../tools/v9/PRODUCT_GROUPS.md#study-196-reverse-the-variable-of-integration).
All 15 eligible direct proofs converted and converted back. In rows
127 and 128, both orientations represent the same integral. The two
extra first attempts in study 194 concern a search preference.

### Study 197. Audit shared logarithm proofs

[Exact comparison](../tools/v9/INDEPENDENCE.md#study-197-check-the-logarithmic-primitive).
Rows 3, 75 and 126 share the logarithm calculation at r = 1/3 with
rows 96 and 114. Under this stricter rule the two remaining components
merge. The catalog cannot supply independent tests of primitive selection.

### Study 198. Freeze the sample transfer design

[Protocol](../tools/v9/evaluation/methods/PROTOCOL.md) and
[policy digest](../tools/v9/evaluation/methods/policy.sha256).
Use the earlier choice of Lines unchanged. Test ten proposed operations
with separate reasons for acceptance. Keep operation data outside the
learner. Shared polynomial model sizes can determine query cost.
Report this limitation even when distinct proof checks succeed.
No evaluation data were generated at this stage.

### Study 199. Test the frozen order on fresh inputs

[Protocol and results](../tools/v9/evaluation/methods/RESULTS.md).
Ten operations with four inputs each passed under all 16 orders.
Lines and Total each needed 498 queries. The median shuffle also used
498. A second run matched the transcript exactly.

### Study 200. Explain all query counts by degree

[Audit](../tools/v9/evaluation/methods/RESULTS.md#study-200-check-the-source-of-the-result).
Degree and schedule predicted all 640 query counts. Despite ten
different symbolic checks, the learner saw one sampling construction.
All 80 damaged answers failed. Keep independent transfer open.

### Study 201. Observe consecutive ratios

[Public follow-up](../tools/v9/evaluation/methods/RESULTS.md#study-201-recover-a-polynomial-from-ratios).
All 40 inputs passed in each order. Lines tied Total at 458 ratio
queries plus 40 anchors. Axes needed 575 ratios. Two distinct quadratic
laws agree on the first 12 ratios for case 22. The thirteenth separates them.

### Study 202. Use rank to select the next ratio

[Method and replay](../tools/v9/evaluation/methods/RESULTS.md#study-202-choose-a-ratio-that-separates-candidates).
The adaptive method matched the best fixed order, using 458 ratios in
all four runs. It cut case 22 from 13 to five ratios under Axes.
Diagonal ratios alone can never identify every polynomial.

### Study 203. Recover ambiguous polynomials with two directions

[Proof and replay](../tools/v9/evaluation/methods/DIRECTIONS.md).
All 20 generated ambiguities were real. A second direction uniquely
recovered all 20, with two horizontal queries each. A written argument
gives the worst-case bound N−1 for N coefficients. Six mutations failed.
The general proof and priority assessment remain separate from replay.

### Study 204. Find a smaller grid for two directions

[Proof and replay](../tools/v9/evaluation/methods/DIRECTIONS.md#study-204-how-many-probe-rows-span-the-grid).
Ranks 3, 15 and 35 gave the law 4d²−1. Both further ranks matched.
Rust checked the five bases and rejected four damaged ones. The written
proof covers all positive degrees. Minimality concerns linear span only.

### Study 205. Reuse a verified grid during search

[Scan comparison](../tools/v9/evaluation/methods/DIRECTIONS.md#study-205-use-the-checked-grid-in-one-pass).
On 20 related inputs, one pass cut point tests from 5,665 to 1,644.
Using the checked grid cut them to 911. All three query logs agreed
exactly. The number of queries stayed at 334. No timing claim.

### Study 206. Reorder a checked grid from the anchor

[Connected search](../tools/v9/evaluation/methods/DIRECTIONS.md#study-206-visit-connected-points-first).
The search used all 334 points tested on 20 examples. All 30 controls
with zeros needed the backup grid. They passed with 920 tests and 428
queries. Seven queries returned two zeros. No new family credit.

### Study 207. Use tree values for direct interpolation

[Proof and timing](../tools/v9/evaluation/methods/DIRECTIONS.md#study-207-interpolate-directly-along-the-tree).
The direct method kept all queries and answers. Median CPU improved
1.32× on 20 examples and 1.06× on 30 controls. One control run slowed
down. Both methods still pay for full grid verification.

### Study 208. Verify the grid in binomial coordinates

[Method and measurements](../tools/v9/evaluation/methods/DIRECTIONS.md#study-208-reduce-the-cost-of-exact-verification).
The new exact check kept all five ranks and rejected four mutations.
Using it in both arms gave median CPU ratios 2.42 and 1.12 in favor
of direct interpolation. One control run still favored the baseline.

### Study 209. Learn a grid rule for more variables

[Proof, prior work and replay](../tools/v9/evaluation/methods/SIMPLEX.md).
Only one of 128 rules fit four small grids. All 17 further predictions
passed. Five damaged proofs failed. The target vector space and rank
are known from finite element theory. Priority for the shift formula
and probe rule remains open. This still counts as one construction.

### Study 210. Generate bases from the endpoint relations

[Proof and replay](../tools/v9/evaluation/methods/SIMPLEX.md#study-210-generate-all-choices-on-the-outer-layer).
All 21 partitions passed and six damaged proofs failed. With all inner
probes fixed, remove one incoming probe per outer endpoint. This gives
13,824 choices in three variables at degree two. These are alternative
probe lists. They earn no additional formula credit.

### Study 211. Extend the relations to arbitrary probe deletions

[Formula and exhaustive tests](../tools/v9/evaluation/methods/SIMPLEX.md#study-211-which-probes-can-we-drop-anywhere).
All 21 sets of relations passed. Six mutations failed. The deletion
test matched direct rank on 16,448 subsets. Of the 11,241 subsets
with distinct endpoints only 5,057 gave bases.

### Study 212. Test the matching shortcut

[Proof and records](../tools/v9/evaluation/methods/SIMPLEX.md#study-212-when-does-a-matching-give-a-basis).
In two variables at degree two, 10 of 1,130 matchable sets failed.
The signs canceled. The signed test agrees with direct elimination.
At degree one a separate graph count matched 24 totals. Published
work covers the multiplication test in three homogeneous variables
and the odd cycle criterion. No novelty credit.

### Study 213. Learn generating functions after substitution

[Derivation and replay](../tools/v9/evaluation/methods/COUNTS.md).
The four degree-one sequences gave no direct fit at degrees up to two.
A tree substitution gave four equations. The verifier checked their
formal logarithmic derivatives and rejected five mutations. All 232
predictions beyond the six input sizes matched the graph count.
The graph interpretation has a written argument.

### Study 214. Estimate the share of successful matchings

[Analysis and replay](../tools/v9/evaluation/methods/COUNTS.md#study-214-how-reliable-is-the-matching-test-at-large-sizes).
For degree one the share by probe fell from 99.13% at six variables
to 31.21% at 4,096. The written proof gives decay proportional to
n^(−1/8). The leading estimate was low at every displayed size.
The verifier checked all 48 exact counts and rejected four changes.

### Study 215. Count public evidence by checker

[Scope and reproduction](../tools/v9/INVENTORY.md). Thirty readers
gave 61 modes and 68 combinations of mode, types and source binding.
The 4,647 distinct inputs within those combinations include exclusions
and controls. Rows 33 and 57 share a normalized proof. Catalog replay
now reports 171 distinct proof records for 172 entries across 152
proved rows. The 42 catalog tests and the batch logging test passed.

### Study 216. Consolidate the checker modes by proof step

[Map and limits](../tools/v9/INVENTORY.md#study-216-group-the-checks-by-proof-step).
All 61 modes were assigned once. Each of 27 candidate steps had
repeated input records. The four working groups have shared steps.
This screen gives no fresh test credit or final template count.

### Study 217. Use the number of failed conditions to guide search

[Selection and replay](../tools/v9/evaluation/witness/RESULTS.md).
Edit won on four public equations with four orderings each. It solved
14 of 16 trials against two for shuffled order. All 34 successes over
seven policies passed formal replay. The 16 trials share one source.
A fresh test of transfer is still needed.

### Study 218. Transfer the frozen witness policy

[Protocol, scores and audit](../tools/v9/evaluation/witness/RESULTS.md#study-218-transfer-to-different-witnesses).
The frozen order solved 32 of 48 fresh cases against 18 for shuffled
order. All 149,937 candidate decisions agreed. Search reproduced all
20,115 proposals. With ten groups by proof step, Edit cost 45.55 per
case against 64.35 for shuffled and 44.54 for Hamming. With four
feedback types it cost 35.68 against 58.79 and 36.93. The benefit of
the extra tie rule is unclear. All norm searches exhausted the budget.

### Study 219. Scramble the failed scores

[Controls and replay](../tools/v9/evaluation/witness/RESULTS.md#study-219-remove-information-from-failed-attempts).
Keeping all successful candidates fixed, Edit dropped from 32 to 11
with a constant loss, eight with reversed loss and a median of 12
across twelve permutations. Blind controls kept every original cost.
The diagnostic reuses the same open cases.

### Study 220. Fit the scores of failed proposals

[Replay and data](../tools/v9/evaluation/witness/RESULTS.md#study-220-predict-a-zero-from-failed-attempts).
On open cases the fitted score predicted eight valid answers. Seven
were previous failures. One false prediction on coin change failed
independent replay. Total charged requests fell from 2,284 to 1,659.
The shape of the score is a hypothesis. A finite fit can miss a penalty.

### Study 221. Identify a sum from magnitudes

[Proof, limits and tests](../tools/v9/evaluation/witness/AXES.md).
Changing one coordinate at a time took at most 1 + 3n readings for
geometric increments with a common nonzero origin. All 12,144 trials
passed replay. Ambiguity required a third step in 11,107 trials.
Interactions between coordinates can escape these checks.

### Study 222. Make one combined test

[Construction and cost](../tools/v9/evaluation/witness/AXES.md#study-222-combine-the-extra-readings).
All 256 designs passed independent replay. Eight axes took 18 readings
instead of 25. The checker compared 256 predictions per eight-axis
case. Distances reached 11. Repeated axes force a range of at least n.

### Study 223. Find the distance needed for pairs

[Corrected proof and tests](../tools/v9/evaluation/witness/AXES.md#study-223-pair-the-unresolved-coordinates).
The first proof missed two decreasing paths that meet at step 2.
The small grid test failed. After correction all 34,608 predictions
passed. Two copies of (17,1,7) defeat all 16 points through step 3.
Step 4 always suffices in the stated class. The general proof is written.

### Study 224. Reverse the exceptional gap equation

[Classification and L0 replay](../tools/v9/evaluation/witness/AXES.md#study-224-generate-all-exceptional-triples).
Seven algebraic certificates passed 89 steps. Seven damaged copies
failed. Reverse generation matched all 200 primitive triples found
by direct search through anchor 4,096. Divisibility has a written proof.

### Study 225. Overlap weighted counts

[Proof and source check](../tools/v9/evaluation/witness/AXES.md#study-225-overlap-the-readings).
A design based on Lindström's coin weighings used 255 counts for
1,024 binary choices. All 21 designs passed. All 168 trials decoded.
The test supplied counts directly. Conversion from magnitudes remains.

### Study 226. Convert magnitudes to counts

[Conversion and tests](../tools/v9/evaluation/witness/AXES.md#study-226-read-magnitudes-directly).
All 28 trials passed, including a zero reply. At 1,024 axes the cost
fell from 3,073 to 2,304 readings. The method requires gaps below
the anchor and at least two selected coordinates per query.

### Study 227. Resolve a sign with a second reading

[Method and table](../tools/v9/evaluation/witness/AXES.md#study-227-use-a-reference-only-when-needed).
All 21 large gap trials passed. At 1,024 inputs mixed weights
required 163 additional readings. This used a separate reference
axis. Missing required replies failed replay.

### Study 228. Reuse one fractional input

[Rule and limits](../tools/v9/evaluation/witness/AXES.md#study-228-use-an-input-as-the-reference).
All 14 mixed trials passed. At 1,024 inputs the count fell from
2,470 to 2,305 with exact fractional readings. An integer control
had no eligible reference. No new independent test group is claimed.

### Study 229. Reuse finite operation results

[Rules and dependency audit](../tools/v9/evaluation/methods/REUSE.md).
Forty changed objects passed direct symbolic replay. Removing a term
or using a different parent failed 200 controls. Four operations had
a fixed correction. All proposal rules were supplied. No extra
template count follows from this test.

### Study 230. Learn a correction

[Fit and controls](../tools/v9/evaluation/methods/REUSE.md#study-230-learn-a-correction-on-three-parents).
On 40 public children a two-product search solved 20 against 16
for copying. After varying four fixed edits it solved 12 of 16
against zero. Four maximum cases still had a hidden square term.

### Study 231. Search for a denominator

[Controlled comparison](../tools/v9/evaluation/methods/REUSE.md#study-231-search-for-a-denominator).
Additional columns and ratio search together solved 24 of 40 and all
16 varied edits. Either change alone gave the old result. Twelve fits
recovered the quadratic vertex value. The common maximizer needs proof.

### Study 232. Lift the ratio into a proof

[Proof and limits](../tools/v9/evaluation/methods/REUSE.md#study-232-infer-the-square-and-the-equality-condition).
Twelve fits produced identical L0 proofs of a bound and conditional
equality. All 64 separated peak controls rejected the predicted
equality. The supplied corrected values passed all 64 checks.

### Study 233. Recover the weighted mean rule

[Training and proof record](../tools/v9/evaluation/methods/REUSE.md#study-233-feed-failures-back-into-the-search).
Three checked failures changed the law. The development score rose
from 16 to 64 of 64. All 64 larger cases passed. Two L0 proofs
use a positive total weight and a common point of equality.

### Study 234. Cover the missing endpoint cases

[Conditions and replay](../tools/v9/evaluation/methods/REUSE.md#study-234-find-the-endpoint-conditions).
Two L0 bounds cover the endpoints. Across 625 parameter pairs, 66
needed the interior rule. Seven gave equal maxima at both ends.
The general coverage argument is written.

### Study 235. Separate the coefficients before proving their signs

[Construction and tests](../tools/v9/evaluation/methods/REUSE.md#study-235-reuse-existing-square-proofs-on-separate-coefficients).
The extended exact step proved 28 tied maximum claims against zero
for that step alone before the change. All 56 equality checks and
28 exact counterexamples passed. The full planner needs a comparison.

### Study 236. Compare both planner configurations

[Timings and coverage](../tools/v9/evaluation/methods/REUSE.md#study-236-compare-the-complete-transformation-planner).
At 25, 100 and 500 ms per case the transformation planner went from
14 to 70 proofs on 70 public cases. It used more CPU on the 56 gains.
All counts repeated. This is one construction.

### Study 237. Recover the right weights

[Change of variables](../tools/v9/evaluation/methods/REUSE.md#study-237-change-the-weights-using-the-assumptions).
The raw split gave no proofs. Changing to weights from the assumptions
gave 48. Removing the coupling assumption gave 48 checked counterexamples.

### Study 238. Rank weights from one prior proof

[Three arms and timings](../tools/v9/evaluation/methods/REUSE.md#study-238-learn-which-assumptions-to-try-first).
At 16 pairs per case, learning changed 8 of 48 to 32. Training on a
different proof left eight wins and increased attempts. All three
arms missed every two-sided case. The inputs share one construction.

### Study 239. Prefer a direct implication test

[Proof of the rule and timings](../tools/v9/evaluation/methods/REUSE.md#study-239-find-which-two-inequalities-imply-the-others).
A determinant check identified the two sufficient inequalities.
The direct order solved 48 of 48 on its first pair against 32 for
the trained order. The planner uses the direct order for two weights.

### Study 240. Try more weights

[Inputs and cost](../tools/v9/evaluation/methods/REUSE.md#study-240-replace-a-weaker-inequality).
Single replacements proved 34 of 48 against zero for the original
order. All 14 misses had extra inequalities mixing all weights.

### Study 241. Recover weights from supporting planes

[Selection proof and timings](../tools/v9/evaluation/methods/REUSE.md#study-241-find-supporting-planes-when-replacement-stalls).
The fallback solved all 48 on the first proof attempt. Full batch
CPU fell from 1,100.52 ms to 679.28 ms. The method still requires
one basis sufficient for the whole interval.

### Study 242. Use all necessary weights

[Construction, proof and checks](../tools/v9/evaluation/methods/CONTACT.md).
The search found repeated factors in the coefficient vector and
proved 16 cases where every fixed basis failed. All 88 deletions
had exact counterexamples. The full workspace run started at study
235 passed 349 tests with one ignored. Later changes have separate
tests. The proof search still expects a constant after division.

### Study 243. Use the slope at a contact

[Interpolation and obstruction](../tools/v9/evaluation/methods/CONTACT.md#study-243-include-the-slope-at-each-contact).
The recovered linear factors proved eight degree-six inputs with
degree-seven coefficients. Eight more failed. A forced negative
coefficient excludes this proof form through degree seven.

### Study 244. Repair the negative factors

[Exact bounds and replay](../tools/v9/evaluation/methods/CONTACT.md#study-244-repair-the-signs-by-a-dependency).
A one-dimensional dependency repairs all eight negative factors
at degree eight. The original eight still pass. The written lower
bound is specific to representations in the supplied weights.

### Study 245. Unbounded degree for a quadratic target

[Argument and certificates](../tools/v9/evaluation/methods/SANDWICH.md).
All 40 lower and upper bounds passed exact replay from saved data and
from fresh search. The proof covers this polynomial representation.
The general argument still needs machine replay. Check whether a
rational coefficient removes the obstruction.

### Study 246. Cancel a positive denominator

[Four weights](../tools/v9/evaluation/methods/SANDWICH.md#study-246-remove-the-degree-cost-with-a-fraction).
The fraction method improved the repeated-factor score from 0 to
80 of 80. Each proof passed L0 replay. All examples share one relation.

### Study 247. Use products outside a path

[Grid proof](../tools/v9/evaluation/methods/SANDWICH.md#study-247-more-than-two-bounds-on-each-side).
Five grid sizes gave 30 proofs. Supporting planes gave zero.
All 80 earlier proofs still passed. Strict positivity can fail at a
rectangle of equalities. The path identity has published precedents.

### Study 248. Force the denominator by pairs of equalities

[Minimum degree](../tools/v9/evaluation/methods/SANDWICH.md#study-248-the-unique-fraction-of-least-denominator-degree).
Six rank tests left one dimension each. The largest had 924 columns.
The general proof is written. Earlier work covers the path polynomial.
The review of rational separators remains open.

### Selected results from studies 220 through 241

[Fitting failed scores](../tools/v9/evaluation/witness/RESULTS.md#study-220-predict-a-zero-from-failed-attempts)
raised the public score to 39 of 48. Eight predictions passed. One
missed a coin penalty. This measures requests only.

[Choosing inputs](../tools/v9/evaluation/witness/AXES.md) exposed a
failure at distance three. The corrected pair rule uses distance four.
Seven algebraic claims passed independent replay. Reverse generation
matched all 200 primitive exceptions through 4,096.

[Reusing one input](../tools/v9/evaluation/witness/AXES.md#study-228-use-an-input-as-the-reference)
cut the cost for 1,024 mixed inputs from 2,470 to 2,305 readings.
All 14 trials passed. This requires exact fractional scores.
These trials share one model and give no extra formula credit.

[Learning corrections](../tools/v9/evaluation/methods/REUSE.md)
solved 24 of 40 changed objects and 16 of 16 varied edits.
[Three failures](../tools/v9/evaluation/methods/REUSE.md#study-233-feed-failures-back-into-the-search)
led to the weighted mean rule. The score rose from 16 to 64 of 64.
The proof passed replay. All 64 larger examples passed.

[Splitting coefficients](../tools/v9/evaluation/methods/REUSE.md#study-236-compare-the-complete-transformation-planner)
raised the transformation planner from 14 to 70 proofs on 70 related
cases at 25 ms each. The gains took more CPU. Both runs agreed.

[Reusing an assumption pattern](../tools/v9/evaluation/methods/REUSE.md#study-238-learn-which-assumptions-to-try-first)
raised coverage from 8 to 32 of 48. A [direct implication test](../tools/v9/evaluation/methods/REUSE.md#study-239-find-which-two-inequalities-imply-the-others)
solved all 48 on the first pair. The planner now uses the direct test.

[Supporting planes](../tools/v9/evaluation/methods/REUSE.md#study-241-find-supporting-planes-when-replacement-stalls)
raised the score for three to five weights from 34 to 48 of 48.
Batch CPU fell from 1,100.52 to 679.28 ms on this construction.


### Study 249. Cancel common factors before proof search

[Zero denominators and four failures](../tools/v9/evaluation/methods/SANDWICH.md#study-249-remove-zeros-before-division).
The repaired method solved 24 valid cases. The verifier also checked
12 counterexamples. There was no improvement to full planner coverage.

### Study 250. Infer a shift from polynomial coefficients

[Transfer test](../tools/v9/evaluation/methods/SANDWICH.md#study-250-transfer-to-centers-that-depend-on-a-variable).
Two groups improved from 0/48 to 42/48 with more elapsed time.
The constant group stayed at 24/24. Six degree-20 inputs remain open.
The earlier workspace run passed 356 tests with one ignored. Its
discover documentation build failed to find the prover crate during
concurrent builds. A separate workspace documentation run passed.

### Study 251. Delete two indices

[Training and test](../tools/v9/evaluation/methods/DELETION.md).
With checked subproblems the fitted operator correction solved 9/16.
Reversing half the training edits gave 16/16. Position parity gave
16/16 for determinant edits. No test target was used in a fit.

### Study 252. Check the local identity first

[Rule audit](../tools/v9/evaluation/methods/DELETION.md#study-252-check-the-rule-before-using-it).
The independent checker rejected the false fit. The first passing
rules solved 32/32. The two operations share one fitting algorithm.

### Study 253. Fit symmetric expressions

[Seventeen laws](../tools/v9/evaluation/methods/SYMMETRIC.md).
Full partition inputs solved both operations through degree 12.
All 126 changes failed symbolic replay.

### Study 254. Learn a rule across degrees

[Model ambiguity](../tools/v9/evaluation/methods/SYMMETRIC.md#study-254-do-lower-degrees-determine-the-next-law).
Degree six left one rotation model and two sign models. The latter
differed first at degree eight.

### Study 255. Request one separating observation

[Choice and results](../tools/v9/evaluation/methods/SYMMETRIC.md#study-255-ask-where-the-surviving-rules-disagree).
Training through four plus two answers chose unique models. All
12 later laws passed. Ten degrees needed no individual reply.

### Study 256. Predict different word symmetries

[Fixed rule class](../tools/v9/evaluation/symmetry/RESULTS.md).
One of four operations passed all eight future degrees. The three
misses produced no forecast. The direct fit proved all 32 cases.

### Study 257. Reuse checked permutation and rotation laws

[Linear combinations](../tools/v9/evaluation/symmetry/RESULTS.md#study-257-combine-checked-laws).
With two parents, two of three public misses passed. Reflection
types at even and odd lengths require different numbers of pairs.

### Study 258. Infer a rule conditional on the remainder

[Conditional reservation](../tools/v9/evaluation/symmetry/RESULTS.md#study-258-let-the-remainder-determine-the-blocks).
With the same new columns, removing the parents cut coverage from
24 to 8. These are development data. The full workspace run through
study 250 passed 360 tests with one ignored. Later binaries passed
their separate replay and lint checks.

### Study 259. Charge for both parents

[Cost and order](../tools/v9/evaluation/symmetry/COST.md).
Learning both parents took 1.570 and 1.575 CPU seconds with replay.
Direct rational elimination took 5.463 and 5.373. Test a faster baseline.

### Selected results from studies 218 through 244

 The [frozen witness test](../tools/v9/evaluation/witness/RESULTS.md)
solved 32 of 48 fresh tasks against 18 for shuffled order. The verifier
checked 149,937 candidates. The learned rule won in eight of ten groups
by proof step. A simpler rule cost slightly less on average under that
grouping. Four groups remain when grouped by feedback type. This tests
search order. Transfer of independent theorem methods remains open.

[Studies 220–241](#selected-results-from-studies-220-through-241)
used failed scores and earlier proofs to improve search. Supporting
planes solved 48/48 related tasks with three to five weights.

[Recovering repeated factors](../tools/v9/evaluation/methods/CONTACT.md)
proved 16 cases that require more weights than variables. The
verifier checked all 88 counterexamples after removing one weight.

[Cancelling added squares](../tools/v9/evaluation/methods/CONTACT.md#study-244-repair-the-signs-by-a-dependency)
repaired eight failed proofs. Degree eight was necessary in the
chosen representation, even though the target had degree six.


### Study 260. Improve the direct baseline

[Integer elimination](../tools/v9/evaluation/symmetry/COST.md#study-260-improve-the-direct-baseline)
reduced direct fitting to 1.201 and 1.218 CPU seconds, beating learning
both parents in both runs. All three full strategies met the budget.
The observation benefit persists. The single-bin test build could not
find static OpenBLAS. The workspace library and binary test command
passed the same solver test with the workspace features.

### Study 261. Change the point evaluator

[Matched values](../tools/v9/evaluation/symmetry/COST.md#study-261-compare-a-general-point-evaluator).
All 1,515 calls agreed. Caching kept direct fitting faster than learning
parents even with a more general point evaluator.

### Study 262. Reduce startup overhead

[Single interpreter](../tools/v9/evaluation/symmetry/COST.md#study-262-reduce-process-startup-overhead).
The same isolation checks passed before each executable. Reuse with
learning took 0.270–0.285 CPU seconds. Direct fitting took 0.826–0.838.
The launcher can change the CPU ranking. Sample counts stayed fixed.

### Selected results from studies 245 through 250

[Four quadratic bounds](../tools/v9/evaluation/methods/SANDWICH.md)
forced minimum polynomial degrees from 3 to 65 in 40 checked cases.
The unbounded growth argument is written. Priority remains open.

[A positive denominator](../tools/v9/evaluation/methods/SANDWICH.md#study-246-remove-the-degree-cost-with-a-fraction)
kept the degree low. The fraction method solved 80 of 80 cases.
The repeated-factor method solved none.

[Path sums](../tools/v9/evaluation/methods/SANDWICH.md#study-247-more-than-two-bounds-on-each-side)
solved all 30 cases with five or six weights. Supporting planes
solved none. A path must cover all gaps that may vanish.

[Minimum denominator degree](../tools/v9/evaluation/methods/SANDWICH.md#study-248-the-unique-fraction-of-least-denominator-degree)
is (m−1)(n−1) for independent bounds. Six exact rank checks agree
with the written proof. Earlier work covers the path polynomial.

[Removing shared zeros](../tools/v9/evaluation/methods/SANDWICH.md#study-249-remove-zeros-before-division)
exposed four missed quartics. Centered squares raised the fraction
method from 8 to 12 of 12. The full planner already solved all 12.

[Variable centers](../tools/v9/evaluation/methods/SANDWICH.md#study-250-transfer-to-centers-that-depend-on-a-variable)
raised the exact step from 24 to 66 proofs on 72 expanded inputs.
Six exceeded the degree limit. All 72 negative controls passed.


### Study 263. Direct symmetric interpolation

[Formula and measurements](../tools/v9/evaluation/symmetry/COST.md#study-263-direct-interpolation-without-a-matrix).
A falling factorial expansion removed elimination. Direct fitting
now beats both reuse arms. The observation counts did not change.

### Study 264. Check the binding from learned rules to actual objects

[Edit proofs](../tools/v9/evaluation/methods/DELETION.md#study-264-check-a-chain-without-redoing-each-object).
The verifier independently reconstructed the edit and the deletion.
It derived all 153 values from earlier proofs. Full replay agreed.
All 72 corrupted chains failed.

### Study 265. Include the smaller proofs in chain replay

[Time and size](../tools/v9/evaluation/methods/DELETION.md#study-265-include-all-smaller-proofs-in-the-replay-cost).
The original symbolic checker used less CPU with chains. They required
more input. Test a faster direct evaluator before choosing a strategy.

### Study 266. Use exact grid verification for both arms

[Degree bounds and timings](../tools/v9/evaluation/methods/DELETION.md#study-266-verify-by-a-complete-grid-of-exact-points).
Direct proof beat the chain on all four input groups. The grid
checked all 153 changes. All 72 corruption controls failed.

### Study 267. Exclude starts by counting prime powers

[Boundary test](../tools/v9/SHIFT_FILTER.md). All 99 prime sets agreed
across two calculations. Integer starts fail on 86 rows for this
method, including row 138. Test row 136 with several double poles.

### Study 268. Recover a moving lower limit

[Search, proof and replay](../tools/v9/DIAGONAL.md). Of 972 trials,
189 exceeded the pole limit, 555 failed at a single index and 227
failed the joint fit. One led to a shifted reciprocal square identity.
Rust recovered both weights and checked row 136 against the original
source. All five mutations failed. All 44 bundle tests passed.
[Coverage](../tools/v9/product_groups.json) reached 19 of 19 products.
The new path has one row. It adds no independent transfer evidence.
The earlier comparison cohort remains fixed. Priority is open.

### Study 269. Transfer the search to row 138

[Partial fractions and block sizes](../tools/v9/DIAGONAL.md#study-269-transfer-to-a-cubic-denominator).
No fit survived 34,540 modular trials. Row 140 passed as a control
at all three block sizes. Test the exact error of paths for row 136.

### Study 270. Compare actual errors by the last step

[Optimal endpoint](../tools/v9/DIAGONAL.md#study-270-minimize-the-actual-error-at-a-fixed-budget).
Recovered a linear threshold valid for all positive shifts. All 776
choices matched exact scans. All 13 corruptions failed. The gain
at budget 96 measures error at fixed cost in steps. Test transfer
to the cubic reciprocal sum.

### Summary of studies 245 through 266

[Polynomial proof limits](../tools/v9/evaluation/methods/SANDWICH.md)
gave 40 checked minimum degrees. A fraction with a positive
denominator removed that degree cost. Six rank checks supported the
written proof for independent bounds. Priority remains open.

[Smaller proofs](../tools/v9/evaluation/methods/DELETION.md)
helped recover two known rules. A local check rejected a fit that
missed seven operator swaps. The first valid fits solved 32/32.

[Learning from symmetric inputs](../tools/v9/evaluation/methods/SYMMETRIC.md)
recovered two classical families. Training through degree four plus
two queries identified all 12 higher laws. Ten used no extra values.
All 126 damaged proposals failed. These are public development cases.

[Frozen transfer](../tools/v9/evaluation/symmetry/RESULTS.md) solved
one of four other word symmetries. Three had no fitting rule.
Direct fitting solved all 32 degrees at higher sample cost.

[Combining checked laws](../tools/v9/evaluation/symmetry/RESULTS.md#study-258-let-the-remainder-determine-the-blocks)
raised development coverage from 8 to 24 of 24. Sixteen used
earlier proofs. The workspace passed 360 tests with one ignored.

[Proof chains](../tools/v9/evaluation/methods/DELETION.md#study-264-check-a-chain-without-redoing-each-object)
reused two local rules across 153 edits. Full checks agreed in
all cases. All 72 damaged chains failed.

[Exact grid checks](../tools/v9/evaluation/methods/DELETION.md#study-266-verify-by-a-complete-grid-of-exact-points)
made direct replay faster than edit chains on both operations.

### Study 271. Find the best endpoint for both sums

[Sign test](../tools/v9/DIAGONAL.md#study-271-transfer-the-error-comparison-to-row-140).
The same test worked on both sums with different scores. It matched
1,552 exact scans. A 512-term reference gave insufficient precision
for the cubic gain. Doubling the reference length resolved it.
Check whether the optima form a path at consecutive budgets.

### Study 272. Certify optimality at every stopping point

[Proof and divisors](../tools/v9/DIAGONAL.md#study-272-one-optimal-path-for-every-stopping-point).
The learned positive divisors gave a sign rule for both axes.
All 1,536 steps matched the best endpoint. Ten corruptions failed.
Check prior work and measure the computational cost.

### Study 273. Check the series and path rule for prior work

[Sources and gaps](../tools/v9/DIAGONAL_REVIEW.md). Checked the original
and shifted numerator forms. Two close linear factors belong to Catalan
sums. The 2014 article still needs full comparison. No novelty credit.

### Study 274. Time matched error bounds

[Two paths](../tools/v9/DIAGONAL.md#studies-274-and-275-measure-the-cost-of-exact-sums).
The learned paths saved steps and time in six cases. Add a control
that uses the original series directly.

### Study 275. Compare direct recurrences

[Three methods](../tools/v9/direct_sum.json). Direct evaluation won
at 2,048 bits for both sums. Reduce generated paths before timing.

### Study 276. Fit a recurrence for a full period

[Common denominator](../tools/v9/PERIODIC.md). Sixteen of 29 fits
passed independent replay. All 48 damaged recurrences failed.
Compare the cost at matching precision.

### Study 277. Evaluate the reduced recurrences

[Thirty cases](../tools/v9/PERIODIC.md#study-277-compare-compressed-paths).
At 2,048 bits the best measured periods reduced elapsed time from
4,942 to 4,129 µs and from 310 to 112 µs. Check the degree limits
and use them to avoid unnecessary fits.

### Study 278. Learn the minimum degree before the fit

[Rank comparison](../tools/v9/PERIODIC.md#study-278-predict-and-verify-the-least-degree).
All 29 degree bounds passed. The new order saved most time on failures.
The independent review matched the cubic (1,1) path to a 2014 precedent.
The workspace passed 363 tests with one ignored through study 272.
A documentation build saw a stale dependency during edits. All seven
documentation suites passed after rebuilding. Lint passed through study 278.

### Study 279. Use integer elimination and include the full workload

[Three paired runs](../tools/v9/period_pipeline.json). The rank test
was common to both methods. Integer elimination saved 1.593 CPU
seconds at the median. Test local generation of the 35 sample pairs.

### Study 280. Run the search from one parent proof

[Local generation](../tools/v9/PERIODIC.md#study-280-generate-all-samples-from-the-parent-in-rust).
The Rust generator used the reverse step order from verification.
All 29 results agreed. Median full CPU cost fell by a factor of 2.92.
Test when a periodic path can remain optimal.

### Study 281. Classify failures of linear rounding

[Proof and finite check](../tools/v9/ROUNDING.md). Integer orbits
classify all budgets for each rational shift. Two searches agreed on
1,260 shifts. All six damaged classifications failed. A short scan
missed 312 exceptional shifts. Study the gaps between failures.

### Study 282. Count errors in the estimate

[Orbit counts](../tools/v9/ROUNDING.md#study-282-count-the-misses)
gave a logarithmic count with bounded error. The forward and inverse
checks agreed for 1,260 shifts. Six altered maps failed. The last
first miss took 45 digits to write. Return to the two open sums.

## Summary of studies 267 through 282

[Starting points](../tools/v9/SHIFT_FILTER.md) ruled out integer starts
for 86 of 99 rational rows in one factorial method. Row 138 needs
an even denominator. All 99 changed prime sets failed.

[Row 136](../tools/v9/DIAGONAL.md) passed independent replay. One of
972 trials led to a proof with a moving lower limit. The Rust fit
recovered both weights. Five damaged cases failed. All 19 binomial
product groups now have a proof. At this stage rows 87 and 138 had numerical evidence only.

[Cubic transfer](../tools/v9/DIAGONAL.md#study-269-transfer-to-a-cubic-denominator)
failed on row 138 in 34,540 trials. Controls passed for all three
block lengths.

[Exact error](../tools/v9/DIAGONAL.md#study-270-minimize-the-actual-error-at-a-fixed-budget)
gave the best endpoint in 776 of 776 cases. At 96 steps the original
error was between 14 and 15 times the minimum for row 136.

[Endpoint transfer](../tools/v9/DIAGONAL.md#study-271-transfer-the-error-comparison-to-row-140)
matched 1,552 exact scans across two sums. Row 140 needs 68 of
96 steps in the first direction. All 82 damaged cases failed.

[One path for all budgets](../tools/v9/DIAGONAL.md#study-272-one-optimal-path-for-every-stopping-point)
gave the least error at all 1,536 tested stops. The proof covers
every positive shift. Ten damaged requests failed.

[Literature review](../tools/v9/DIAGONAL_REVIEW.md) found related
series and earlier path methods. The full 2014 paper remains unchecked.
Priority stays open for row 136 and the optimization rule.

[Exact timing](../tools/v9/DIAGONAL.md#studies-274-and-275-measure-the-cost-of-exact-sums)
showed that the learned path saved steps at six widths. A direct
recurrence was faster for both sums at 2,048 bits.

[Repeated paths](../tools/v9/PERIODIC.md) gave 16 checked recurrences.
All 48 mutations failed. For row 140 at 2,048 bits, the fastest
measured recurrence took 112 µs against 310 µs for the original.

[Degree checks](../tools/v9/PERIODIC.md#study-278-predict-and-verify-the-least-degree)
proved all 16 minima and ruled out degree 16 or less for all 13 misses.
Fitting fell from 92.607 to 2.138 seconds. Most savings came from
failed searches. One generated series has a 2014 precedent.

[Full comparison](../tools/v9/PERIODIC.md#study-279-include-sample-generation-and-verification)
reduced median CPU time from 4.066 to 2.473 seconds by solving
with integers. Both methods used the rank test and included replay.

[Local generation](../tools/v9/PERIODIC.md#study-280-generate-all-samples-from-the-parent-in-rust)
recovered all 29 outcomes from two parent proofs. Full median CPU
time fell from 2.221 to 0.760 seconds including verification.

[Path classification](../tools/v9/ROUNDING.md) found a repeating optimum
for row 136 and an irrational limiting slope for row 140. A linear
estimate misses infinitely often at 426 of 1,260 rational shifts.
A scan through 512 steps found only 114 of those shifts.

[Miss counts](../tools/v9/ROUNDING.md#study-282-count-the-misses) grow logarithmically at the 426 exceptional shifts. Both checks agreed.


### Study 283. Recover a series from a second boundary zero

[Proof and scope](../tools/v9/HALF_ORIGIN.md). The Rust generator
received only the five checked inverse π parents. Row 68 gave
weights 12 and −6 for a unit target. The source matched row 87
after scaling. All five changed inputs failed. Only row 87 changed
in the 155-row bundle. The first replay test for a changed parent
stopped at the new link check. Changing the linked copy too restored
the direct rejection test. All 47 replay tests passed. The audit
of 131,072 subsets lost row 87 when it removed the parent method.
The main proof step still belongs to two-index cancellation.

### Study 284. Compare the translated sum with earlier work

The [source comparison](../tools/v9/HALF_ORIGIN.md#study-284-check-related-series)
confirms the published parent. The search did not resolve priority
for the half step. A separate search for (3n−1)4^n with 7ζ(3) and
squared binomial coefficients did not settle row 138.

The inventory now covers 4,649 inputs in 70 interfaces and 63 modes.
The count stays at 27 reviewed steps. The workspace passed 365 tests
with one ignored before the new origin test. A documentation run saw
the source change during compilation. All documentation suites passed
after rebuilding. The new test passed with workspace features.
The single-package build could not find static OpenBLAS. Workspace
lint and format checks passed after the fixes.

### Study 285. Predict the boundary from the term ratio

[Two exact counts](../tools/v9/ORIGIN_FILTER.md) ruled out every
nonintegral shift in the positive slope model for 52 of 99 rows.
All 198 altered lists failed. The quarter parent predicted both
changes on the boundary of row 87. Mixed signs leave only a half
step for row 138. Test whether that exception gives a usable limit.

### Study 286. Reject a growing boundary before fitting weights

[Mixed signs](../tools/v9/ORIGIN_FILTER.md#study-286-a-peak-that-moves-to-infinity)
allow the half shift but give a peak with growth factor 16/9 in
one pair at rate 1/4. All 396 checked maxima agreed and 1,188
mutations failed. Look for a proof with cancellation or a different
choice of factors. Row 138 remains numeric.

### Study 287. Recover the limiting rate from a repeated pole

[Prime orders](../tools/v9/ORIGIN_RATE.md) give a necessary condition
even with both slope signs and signed cancellation. The first check
hit a fractional order on row 137. Scaling the 3 order by two fixed
the representation. The 1,188 cases agreed and 297 mutations failed.
No rational position permits a unit rate on 78 of 99 rows in this
model. Next test the theorem on actual two-index certificates.

### Study 288. Check the central pole and exhaust the first step

[Centered row 2](../tools/v9/ORIGIN_POLES.md) gives the predicted
absolute rate one. The local multiplier has a double pole. Trying
to preserve a full cubic pole led to an exclusion for products
with integer factors. The first symbolic search was slow. The
written argument reduced arbitrary orders to 58 lists. Two exact
enumerations rejected all of them. Five changed batches failed.
The surviving direction is to allow a simple pole in the difference.

### Study 289. Classify the centered even products

[Allowing a simple pole](../tools/v9/CENTERED.md) recovered the
known proofs of rows 2 and 140. A joint degree argument excluded
the last numerator factor for every integer j≥2. The two finite
calculations agreed on 1,540 cases. Six changed batches failed.
Next investigate whether extra weights can avoid this restriction.

### Study 290. Reduce arbitrary even polynomial weights

[Degree and pole bounds](../tools/v9/CENTERED_WEIGHT.md) turn
rational dependence on N into a finite rank question. Two methods
found full column rank for j=2 through 16. The largest test had
747 rows and 586 columns. All 15 changed widths failed. The proof
requires the central coefficient to stay fixed. Study the relation
to existing methods for rational solutions of difference equations.

### Study 291. Check earlier methods and repeat the rank test

[Prior work](../tools/v9/CENTERED_WEIGHT.md#study-291-compare-with-existing-methods)
uses polynomial reduction, denominator bounds and recurrences for
the weights. Both parent constructions have precedents. The specific
exclusion still needs external review. Rebuilding the independent
checker reproduced all 15 ranks. Try coefficients given by a recurrence.

### Study 292. Use a recurrence for the weights

[Finite differences](../tools/v9/CENTERED_STEP.md) now have an
isolated Rust generator and independent replay. The coefficient of
1/x at infinity explains the free choice where division fails.
All 1,326 differences passed across 93 sequences. All 124 mutations
failed. The sequences share one construction. No infinite sum or
new catalog entry follows from this check.

### Study 293. Measure the cost of rational replay

[Integer evaluation](../tools/v9/CENTERED_STEP.md#study-293-clear-denominators-once-per-step)
reduced replay CPU from 14.744 to 0.086 seconds on 93 sequences.
Both runs around the old binary gave the same time to three decimal
places. The change affects arithmetic cost, with no learning credit.

### Study 294. Determine the constant at infinity

[Upper boundary](../tools/v9/CENTERED_STEP.md#study-294-remove-the-upper-boundary).
One choice makes every shift s/j exact. Eleven values passed the
input bound. Eleven valid finite sequences failed the upper limit
as expected. Direct partial fractions agreed on 268 sums. The
other 20 choices exceeded the input representation. Derive their
values from two checked parent sequences.

### Study 295. Combine two checked differences

[Two parents](../tools/v9/CENTERED_STEP.md#study-295-combine-two-checked-sequences)
recovered 31 coefficients up to 542 bits without changing input limits.
All 93 damaged pairs failed. The 1,984 independent corrections
matched the two endpoint constants. All the sums are related by
explicit differences and count as one construction.

## Summary of studies 284 through 295

[Prior work](../tools/v9/HALF_ORIGIN.md#study-284-check-related-series)
confirms the parent of row 87. Priority for the shift remains open.

[Boundary counts](../tools/v9/ORIGIN_FILTER.md) excluded positive
slopes for 52 of 99 rows in one rational boundary model. All 198
changed lists failed. Row 138 needs a half step for mixed signs.

[Mixed signs](../tools/v9/ORIGIN_FILTER.md#study-286-a-peak-that-moves-to-infinity)
gave exponential growth for one product at the required rate.
Two checks agreed on 396 peaks. All 1,188 mutations failed.

[The repeated pole test](../tools/v9/ORIGIN_RATE.md) rules out a unit
limiting rate for 78 of 99 rows under its assumptions. For row 138
the only absolute rates are 4, 1/64 and 1/4. All 297 mutations failed.

[Centered row 2](../tools/v9/ORIGIN_POLES.md) gave the predicted rate.
A cubic pole condition reduced to 58 lists with no survivors. Five
changed batches failed.

[Even products](../tools/v9/CENTERED.md) with a simple pole in the
difference gave only the two known parents. Both calculations
agreed on 1,540 checks. Six changed batches failed.

[Extra weights](../tools/v9/CENTERED_WEIGHT.md) failed for j=2 through 16.
A degree bound and two rank checks excluded every even polynomial
weight with rational coefficients in the step index in this model.

[Published methods](../tools/v9/CENTERED_WEIGHT.md#study-291-compare-with-existing-methods)
allow recurrence coefficients beyond this exclusion. Priority for
the classification remains open. All 15 ranks passed a second run.

[Recurrence weights](../tools/v9/CENTERED_STEP.md) succeeded on 1,326
finite differences. The engine handled a zero divisor by finding a
free coefficient. All 124 changed cases failed.

[Integer replay](../tools/v9/CENTERED_STEP.md#study-293-clear-denominators-once-per-step) took 0.086 CPU seconds on 93 sequences. The old replay took 14.744. This measures arithmetic only.

[Upper boundary](../tools/v9/CENTERED_STEP.md#study-294-remove-the-upper-boundary)
checks accepted 11 choices and rejected 11 valid finite sequences
with a wrong limit. Partial fractions confirmed 268 sums.


### Study 296. Measure cancellation for every polynomial weight

[Interpolation at zero](../tools/v9/CENTERED_STEP.md#study-296-a-lower-bound-for-cancellation)
gave 72 lower bounds. All 144 mutations failed. At j=2 and N=96
one term exceeds the answer in magnitude by at least 2^165.
The written exponential estimate covers every fixed j. Investigate
which grid points give the sharpest bound.

### Study 297. Minimize the largest term

[Weighted alternation](../tools/v9/CENTERED_LOSS.md) certified 72
infinite-grid minima. All 216 replays passed and 144 mutations failed.
Transporting earlier optima saved 210 exchanges over adjacent starts.
The relaxed polynomial need not preserve the sum.

### Study 298. Compare a direct spacing rule

[Three rotations](../tools/v9/CENTERED_LOSS.md#study-298-compare-with-direct-spacing)
gave median CPU 1.358 seconds for direct spacing and 1.411 for
reuse. Direct spacing saved 83 exchanges. This public result limits
the transfer claim. Test a scale law independently of the chosen grid.

### Study 299. Check adjacent points and bound the tail

[Decreasing ratios](../tools/v9/CENTERED_LOSS.md#study-299-check-adjacent-points)
reduced median CPU time from 1.418 to 0.174 seconds. Review found
a gap of one point before the tail bound. Both scans now include
the boundary. All 72 answers stayed the same and 144 damaged
cases failed. Reuse still lost to direct spacing.

### Study 300. Test failures away from selected points

[Exhaustive small grids](../tools/v9/CENTERED_LOSS.md#study-300-test-exact-but-insufficient-witnesses)
gave 23 valid certificates and 39,736 with exact alternation
but a larger peak elsewhere. Both checks agreed with the independent
scan. The workspace test run started after study 295 finished
with 368 passed and one ignored.

### Study 301. Transfer between nearby grids

[Shift reuse](../tools/v9/CENTERED_LOSS.md#study-301-reuse-across-shifts)
reduced exchanges from 1,228 to 401 and median CPU time from
1.486 to 1.119 seconds on 480 public tasks. Every index stayed
fixed or fell by one across 2,240 shift pairs. Test the shortest
allowed lengths before using this observation.

### Study 302. Check short grids

[Short grids](../tools/v9/CENTERED_LOSS.md#study-302-test-short-grids)
gave no failure of the proposed index rule across 24,800 pairs.
All 2,480 full checks matched the local checks. A proof remains
open. Switch to another type of reuse to test generality.

### Study 303. Replace trees with two attachment points

[Boundary profiles](../tools/v9/TREE_BOUNDARY.md) gave 16 verified
pairs with different underlying trees. All four counts are needed.
The checker identified 38 false matches and passed 48 controls.
Some examples share a smaller proof. Look for a rule that works
at any number of ports.

### Study 304. Force one missing boundary count

[Parity selection](../tools/v9/TREE_BOUNDARY.md#study-304-can-we-omit-one-entry-for-general-graphs)
gave a written proof for any number of ports in general graphs.
The local rule and 5,460 deletion tests passed. All 504 mutations
failed. The graphs need 2k + 2^(k−1) vertices. Try a chain.

### Study 305. Bound the size and degree

[Layered parity](../tools/v9/TREE_BOUNDARY.md#study-305-a-chain-with-bounded-degree)
uses 6k−4 vertices for k≥2 and degree at most nine. A bijection
cancels partial paths. Direct counting passed 5,460 deletion tests.
All 504 mutations failed. Compare with a lower bound.

### Study 306. Bound the size from below

[Neighborhood counts](../tools/v9/TREE_BOUNDARY.md#study-306-a-lower-bound-for-every-separating-pair)
give a lower bound of k+(k−1) log(2)/log(φ) vertices for k≥3.
The integer version gives 15 at k=6. Both constructions passed
252 checks in total. All 252 identical copies failed.

### Study 307. Group positions and remove unused vertices

[Two-bit ends](../tools/v9/TREE_BOUNDARY.md#study-307-group-the-end-positions)
cut the six-port construction from 32 vertices to 22–28.
The same independent checks passed. The size gap remains.

### Study 308. Count labels shared by both graphs

[Common labels](../tools/v9/TREE_BOUNDARY.md#study-308-use-common-neighborhoods)
give 3k+1 vertices for k≥5. The bounds 7 and 12 are attained for
three and four ports with no deletion. All 378 pairs passed finite
checks. The six-port lower bound rose from 15 to 19.

### Study 309. Close the five-port gap

[Extra labels](../tools/v9/TREE_BOUNDARY.md#study-309-the-five-port-minimum)
give 3k+2 vertices for k≥5. At five ports with no deletion the
minimum is 17. The exhaustive check of 14,950 choices found at
most 30 of 32 required unions. All 378 construction checks passed.

### Study 310. Exclude all smaller six-port pairs

[Finite exclusions](../tools/v9/TREE_BOUNDARY.md#study-310-the-six-port-minimum)
ruled out 20 and 21 vertices. The final Rust check kept all
1,674 relevant pairs of graphs on six empty labels. An exploratory
grouping by degree data was insufficient for a proof and was dropped.
The compact example attains 22 vertices with no deletion.

### Study 311. Reuse the count conditions on a smaller graph

[Pure subsets](../tools/v9/TREE_BOUNDARY.md#study-311-apply-the-same-test-to-the-empty-labels)
give a smaller instance on the empty labels. This extends the
3k+4 bound to all k≥6. The finite capacity tests passed on 378
examples. Next combine the reduction with independent sets.

### Study 312. Improve the linear lower bound

[Independent sets of ports](../tools/v9/TREE_BOUNDARY.md#study-312-a-larger-coefficient-of-k)
give at least 10k/3 vertices for k≥6 and one more for k≥17.
Integer tests agreed through 256 ports. They require at least
856 vertices there. The compact example has 1,272 at T empty.
This remains one proof family. Check related work before any
priority assessment.

### Study 313. Compare the graph question with earlier work

[Source review](../tools/v9/TREE_BOUNDARY.md#study-313-check-earlier-work)
identified the two-label exclusions as special cases of the known
union basis theorem. The graph size question also requires counts
by union with signs. Priority remains open. No new template or
novelty credit was assigned.

### Study 314. Replay the algebra in the existing kernel

[Affine elimination](../tools/v9/TREE_BOUNDARY.md#study-314-search-for-the-induction-coefficient)
found 1/3 as the largest proved coefficient among 181 tested.
The six cases use a corrected premise at r=2. The 67 certificates
passed 1,515 L0 steps. All 134 changes failed. Test the other
120 coefficients with exact counterexamples.

### Study 315. Infer one counterexample from many

[Reverse elimination](../tools/v9/TREE_BOUNDARY.md#study-315-find-where-the-affine-proof-fails)
settled all 120 unproved slopes in the linear model. A second
search on the boundary gave one affine rule from two examples.
All 118 further predictions passed. Test the full interval.

### Study 316. Replay an infinite family of counterexamples

[The parametric checker](../tools/v9/TREE_BOUNDARY.md#study-316-prove-the-limit-for-every-larger-coefficient)
used 33 L0 steps and rejected 15 changes. Every c>1/3 fails
for the specified homogeneous implication. This limits the
proof strategy. It leaves other graph arguments open.

### Study 317. Compare prior proof order with a direct order

[Four public settings](../tools/v9/AFFINE_TRANSFER.md) gave 163
accepted goals. Using the last proof saved 46 pivots. Direct input
ranking saved 386. A shuffle reduced the reuse saving to 12.
Test actual proof composition with persistent processes.

### Study 318. Reuse the actual proof

[Pair sums](../tools/v9/AFFINE_TRANSFER.md#study-318-add-two-earlier-proofs)
solved 110 of 163 by addition against 64 using premises alone.
Pivots fell from 604 to 288. Median CPU fell from 0.108 to
0.096 seconds. Convex goals had no hits. Test proof fragments.

### Study 319. Learn parts of affine proofs

[Weighted combinations](../tools/v9/AFFINE_TRANSFER.md#study-319-reuse-weighted-parts-of-a-proof)
cut 604 pivots to 63. Convex matches rose from zero to 40.
Replaying 98 extra certificates erased the time saving.
Check only parts selected for a derivation.

### Study 320. Pay for a lemma when used

[Delayed replay](../tools/v9/AFFINE_TRANSFER.md#study-320-check-parts-at-first-use)
saved zero checks in the original order and 16 after shuffling.
There was no consistent CPU advantage. Prefer checked rows before
requesting additional proof work.

### Study 321. Try verified parents first

[Two passes](../tools/v9/AFFINE_TRANSFER.md#study-321-prefer-checked-parents)
saved 46 extra checks in order and 49 after shuffling. Whole
proofs still won on CPU. Keep this method separate from counts
of mathematical families.

### Study 322. Exchange proof inputs

[The binding audit](../tools/v9/PROOF_BINDING.md) reproduced
all 70 inventory digests. All 54 original proofs passed. Of
54 exchanges only a stronger tail proof passed. All 1,560 wrong
finite pairings failed. Four [damaged memory entries](../tools/v9/AFFINE_TRANSFER.md#cache-integrity)
also failed. The test verifies input binding and gives no count
of independent families.

### Study 323. Reuse exact proof weights

[Variable matching](../tools/v9/AFFINE_TRANSFER.md#study-323-keep-the-weights-and-change-the-variables)
used 14 seed proofs and 149 matches. Independent permutations of
variables and premises preserved the totals. The matches are
substitutions and have no separate formula credit.

### Study 324. Transfer just the signs

[Changed coefficients](../tools/v9/AFFINE_TRANSFER.md#study-324-change-the-coefficients-of-the-system)
broke all 163 fixed-weight matches. Reusing the sign pattern
and solving the smaller system restored all 163. Direct search
also solved every case. No independent group credit.

### Study 325. Learn local steps on short proofs

[Sign rules](../tools/v9/AFFINE_TRANSFER.md#study-325-learn-local-cancellation-rules)
transferred to 16 longer inputs across 128 permutations. Full
elimination made the same 1,491 combinations. Other settings alone
solved zero. Test additional premises with a direct pruning control.

### Study 326. Compare pruning with a direct width rule

[Extra premises](../tools/v9/AFFINE_TRANSFER.md#study-326-add-redundant-premises)
left 17 full searches without an answer. Width selection and
the learned rules both solved 128 of 128. Width won on combinations.
These were repeated versions of 16 goals.

### Study 327. Test dense mixtures

[All 64 rows](../tools/v9/AFFINE_TRANSFER.md#study-327-fill-every-available-row)
left 23 of 128 successes for the most common width. Minimum
width and the learned rules solved all 128. Minimum width used
fewer combinations. Test short unrelated assumptions.

### Study 328. Add shorter assumptions

[Nonnegativity constraints](../tools/v9/AFFINE_TRANSFER.md#study-328-add-nonnegativity-assumptions)
defeated minimum width on all 64 trials. Multiple width attempts
and both rule sets recovered every proof. The width tests still
used fewer combinations. Try intrinsically mixed premises.

### Study 329. Force two different widths

[Projected systems](../tools/v9/AFFINE_TRANSFER.md#study-329-prove-that-one-width-cannot-suffice)
gave 74 full proofs. Each width alone failed by 148 verified
counterexamples. Own rules solved 21 and pooled rules solved 34.
Try learning from verified projections of the seeds.

### Study 330. Train on projections of the parents

[Zero substitutions](../tools/v9/AFFINE_TRANSFER.md#study-330-generate-checked-projections)
gave 46 replayed training proofs. Coverage rose from 21 to 74
on the original groups. Full elimination used the same number
of combinations. Test these rules with redundant assumptions.

### Study 331. Combine both kinds of change

[Mixed inputs](../tools/v9/AFFINE_TRANSFER.md#study-331-mix-widths-and-redundant-premises)
gave 74 successes for projected rules and 51 for full elimination.
Cumulative widths solved all 74 in 0.065 CPU seconds. Projected
rules took 0.189 with repeated training data transfer.

### Study 332. Remove repeated extraction

[One extraction per pool](../tools/v9/AFFINE_TRANSFER.md#study-332-extract-once-per-batch)
reproduced all work counts. Training and replay took 0.094 seconds
for own rules and 0.100 for pooled rules. Cumulative width took
0.065. Move from finite search to induction.

### Study 333. Extend a triple inequality

[Four-point tests](../tools/v9/CHORD.md) gave 153 proved cases
with the same two steps and 512 exact counterexamples. All 665
mutations failed. The chain argument has published precedents.
The workspace run started at study 322 passed 371 tests with
one ignored. Later binaries have separate replay checks.

### Study 334. Infer a condition for chain tests

[The symbolic check](../tools/v9/CHORD.md#study-334-learn-when-the-two-steps-work)
used 32 proved cases. The unique quadratic predicted all 633 remaining
public cases. Replay took 1,281 steps for the implications and witness
identities. All 23 invalid inputs failed. The polynomial basis was given.
Next, remove that basis and learn from edge values alone.

### Study 335. Remove the polynomial basis

[Edge values](../tools/v9/CHORD.md#study-335-remove-the-polynomial-basis)
from 64 samples gave a three-term law. It matched 2,596 additional
evaluations. The verifier checked the algebra for arbitrary positive
weights in 31 steps. All 23 mutations failed. Next, test longer rows.

### Study 336. Reuse a learned relation on longer rows

[Exponent matching](../tools/v9/CHORD.md#study-336-longer-tests)
generated 20 implications through eight points. All passed in 735
steps. All 130 damaged proofs failed. A zero law left no proofs.
Next, check which assumptions each proof needs.

### Study 337. Remove one assumption from a verified proof

[Normalization](../tools/v9/CHORD.md#study-337-which-equations-are-necessary)
gives a written criterion for each row length. Removing one equation
at a time gave 70 exact counterexamples. All 280 invalid pairs failed.
Next, check the normalized rows past the polynomial degree limit.

### Study 338. Infer shorter rows

[Majority differences](../tools/v9/CHORD.md#study-338-infer-shorter-rows)
reduced the proof degree to three. Both four-point attempts tied.
All 462 reduced proofs for 5 through 32 nodes passed. All 462
mutations failed. Next, test the change of variables separately.

### Study 339. Link both forms of each row

[Column and row factors](../tools/v9/CHORD.md#study-339-check-each-variable-change)
gave 56 pairs of implications covering 133,637 uses. They passed in
364 steps. All 112 mutations failed. Composition is written. Next,
test which local checks control a full list.

### Study 340. Learn a rule for five points

[Neighboring pairs](../tools/v9/CHORD.md#study-340-from-neighboring-pairs-to-the-full-list)
gave all 1,820 equations from 91 seeds at size 16. Consecutive
quadruples fail. All 72 invalid traces failed. The general induction
is written. Next, test whether each seed is necessary.

### Study 341. Test the size of the seed list

[One removal per test](../tools/v9/CHORD.md#study-341-remove-a-neighboring-pair-test)
gave 455 exact counterexamples and 909 rejected controls. The closed
form matched all 37,128 weights. A derivative argument bounds the
number of seeds for polynomial propagation. Next, check the formula
symbolically including the borders.

### Study 342. Vary the size of the error

[Symbolic replay](../tools/v9/CHORD.md#study-342-a-variable-change-at-a-single-pair)
caught a wrong corner gap. Replacing g with g−1 gave 16 accepted steps
over five positions. Both changes of the cross term failed.

### Study 343. Compare the propagation rule with earlier work

[The source comparison](../tools/v9/CHORD.md#study-343-earlier-local-propagation-results)
found the same local equations and propagation principle in work on
friezes. Priority for the explicit example remains open. Next, check
whether replacing equations with inequalities preserves propagation.

### Study 344. Sign conditions require every test

[Two constructions](../tools/v9/CHORD.md#study-344-every-inequality-can-fail-alone)
gave 930 accepted counterexamples. All 1,858 incorrect pairs failed.
A written duplication argument covers arbitrary finite size. Next,
replay its local sign changes independently.

### Study 345. Verify the point insertion

[Two local proofs](../tools/v9/CHORD.md#study-345-check-the-duplication-step)
used 19 steps. Three mutations failed. The base table also passed.
Next, impose the triangle inequalities by moving toward circle chords.

### Study 346. Move to strict metrics

[Geometric means](../tools/v9/CHORD.md#study-346-impose-all-strict-triangle-inequalities)
preserved both signs in 25 L0 steps. At most 13 rounds gave strict
metrics for all 930 cases. All 930 flat controls failed. The general
limit argument is written. Next, compare prior work and test reuse
of the metric construction on other sign patterns.

### Study 347. Separate the ordered question from metric space results

[The comparison](../tools/v9/CHORD.md#study-347-scope-of-the-metric-comparison)
found related metric rigidity results. Priority remains open.
Next, classify the strict patterns on five points with exact witnesses
and use the learned five-point relations for exclusions.

### Study 348. Classify five-point patterns

[All 243 cases](../tools/v9/CHORD.md#study-348-classify-all-five-point-signs)
gave 83 exact metrics and 160 impossibility proofs. All 243 mutations
failed. Workspace tests through study 339 passed 371 with one ignored.
Next, test whether the classification suffices at six points.

### Study 349. Complete the strict six-point classification

[Six points](../tools/v9/SIX.md) gave 4,147 exact metrics among
32,768 strict patterns. Five-point checks excluded 28,572. The
remaining 49 contradictions used 2,469 L0 steps. All 4,196
sign changes failed. Random sampling missed feasible cases.
A search that adjusts the worst margin found all missing metrics.
Next, check prior results and include zeros.

### Study 350. Compare with Wick sign conditions

[The sign scan](../tools/v9/SIX.md#study-350-test-the-wick-sign-conditions)
left nine impossible strict cases after all 256 nontrivial relations.
There are 84,757 surviving candidates when zeros are allowed.
Next, test all individual edge signs at smaller sizes.

### Study 351. Check the smaller nonzero cases

[Cycle search](../tools/v9/SIX.md#study-351-the-first-failure-with-all-signs-nonzero)
recovered 72 cases missed by the grid. All 808 normalized five-index
patterns passed and 2,424 mutations failed. The general nonzero
threshold uses finite enumeration. Next, allow zeros on smaller sets.

### Study 352. Allow zero entries in the smaller sign problem

[Forest normalization](../tools/v9/SIX.md#study-352-allow-zero-signs)
gave 25,647 exact witnesses. All 25,647 damaged pairs failed.
Next, audit normalization by scanning all 3^15 assignments.

### Study 353. Audit every five-index assignment

[The full scan](../tools/v9/SIX.md#study-353-a-direct-audit-of-the-threshold)
matched 404,217 assignments among 14,348,907 with integer witnesses.
An explicit six-index failure passes 256 sign checks and gives a
61-step contradiction. Next, package the proof with a separate
prior-work assessment.

### Study 354. Test the tropical Wick conjecture

[The two-row certificate](../tools/v9/TROPICAL.md) passes 76 generator
tests and gives one unique minimum in their sum. It uses the seven
exceptions of Noble and Williams D₂. The implication in Rincón
already connects their result to the conjecture. All 22 mutations
failed. No priority claim. Next, test minimality of the binary example.

### Summary of studies 245 through 353

**Symmetry comparison.** [The direct interpolation formula](../tools/v9/evaluation/symmetry/COST.md#study-263-direct-interpolation-without-a-matrix)
solved three public tasks in 0.153–0.155 CPU seconds with 810 observations.
Learning and reuse took 0.275–0.278 seconds with 52 observations.
Reuse saved samples. The best direct solver saved CPU.

[Earlier work](HISTORY.md#selected-results-from-studies-218-through-244)
tested search order, learned corrections and reused proof steps.
Independent transfer of theorem methods remains open.

[Studies 245–266](HISTORY.md#summary-of-studies-245-through-266) cover proof limits,
symmetry tests and proof chains.

[Studies 267–282](HISTORY.md#summary-of-studies-267-through-282)
proved row 136 and found optimal paths for two series. A linear estimate
fails infinitely often for 426 of 1,260 shifts. Two exact counts agreed.

[Row 87](../tools/v9/HALF_ORIGIN.md) passed replay. The engine found
a second starting point in row 68 and recovered both weights.
Five damaged cases failed. The limit has a written proof. This is
reuse on public data. It adds no independent test group.

[Studies 284–295](HISTORY.md#summary-of-studies-284-through-295)
found limits on two-index proofs. For row 138 the [repeated pole
test](../tools/v9/ORIGIN_RATE.md) excludes one approach. Its status
remains numeric.

[Recurrence weights](../tools/v9/CENTERED_STEP.md) worked where a
rational function failed. The engine combined two checked proofs
to cancel a boundary term for 31 factors. All 1,984 corrections
agreed and 93 damaged pairs failed. This gives one construction.

[Studies 296–302](../tools/v9/CENTERED_LOSS.md) bounded cancellation.
Adjacent checks cut CPU time from 1.418 to 0.174 seconds after a
boundary fix. Reuse across shifts cut exchanges from 1,228 to 401
and CPU time from 1.486 to 1.119 seconds on 480 public tasks.
The observed index rule held for 24,800 more shift pairs.
Its general proof remains open.

[Studies 303–311](../tools/v9/TREE_BOUNDARY.md) checked 16 interchangeable
tree pairs. For general graphs three designs each passed 5,460
deletion checks. The minimum sizes for 3, 4, 5 and 6 ports with
no deletion are 7, 12, 17 and 22. A smaller copy of the counting
problem gives a lower bound of 3k+4 for k≥6. The general proof
is written and uses exact Rust checks of finite cases.

[Reusing the smaller problem](../tools/v9/TREE_BOUNDARY.md#study-312-a-larger-coefficient-of-k)
raises the lower bound to 10k/3 vertices for k≥6. Integer tests
agreed through 256 ports. The gap there is 856 to 1,272.

[Earlier work](../tools/v9/TREE_BOUNDARY.md#study-313-check-earlier-work)
already implies the two-label exclusions. Priority for the full
graph result remains open.

[Studies 314–316](../tools/v9/TREE_BOUNDARY.md#study-314-search-for-the-induction-coefficient)
replayed 67 affine proofs. The engine inferred a counterexample
from two points. Another 118 matched. The checker proved the
rule for all c>1/3 in 33 L0 steps. This limits one proof method.

[The binding audit](../tools/v9/PROOF_BINDING.md) reproduced all 70
inventory digests. All 54 original proofs passed. Only a stronger
error bound survived exchange. All 1,560 wrong finite pairs failed.

[Studies 317–332](../tools/v9/AFFINE_TRANSFER.md) proved 163 public
inequalities and reused fixed weights on 149. At longer lengths
74 problems needed two row widths. All 148 restricted claims
had exact counterexamples. Training on 46 checked substitutions
restored all 74 proofs. With extra premises, the direct width
strategy took 0.065 CPU seconds. Reuse took 0.094.

[Chain tests](../tools/v9/CHORD.md) gave 153 proved cases with one
shared proof and 512 disproved cases. The chain argument is known.

From 32 examples the engine learned one quadratic equation. It
predicted the other 633 cases. The verifier checked both implications
and the counterexample identities for real coefficients in 1,281 steps.

Using only edge values gave a three-term equation. It matched 2,596
more evaluations. The check for arbitrary positive weights took 31 steps.

[Longer rows](../tools/v9/CHORD.md#study-336-longer-tests) reused the
law on 20 implications through eight points. All 130 mutations failed.

Removing one equation at a time gave 70 exact counterexamples. All
280 invalid pairs failed. The proof for all lengths is written.

A majority rule reduced proof degree to three. It tied at length
four. All 462 reduced proofs from 5 to 32 points passed.

The change of variables passed in both directions for 56 patterns.
All 112 mutations failed. Composition remains a written argument.

At 16 points, 91 equations on neighboring pairs implied all 1,820
equations. Consecutive quadruples alone failed.

Removing each neighboring pair test gave 455 exact counterexamples.
A written lower bound is sharp for this propagation method.

Replay corrected the corner gap to g−1. All five cases then passed.
[Earlier work](../tools/v9/CHORD.md#study-343-earlier-local-propagation-results)
covers the propagation principle. Priority for the witness is open.

[Either inequality direction](../tools/v9/CHORD.md#study-344-every-inequality-can-fail-alone)
requires every test on arbitrary positive weights. The checker accepted
930 counterexamples. The general proof uses a written duplication step.

The two local steps for duplication passed in 19 steps. All three
mutations failed. Priority for the sign result remains open.

[Strict triangle inequalities](../tools/v9/CHORD.md#study-346-impose-all-strict-triangle-inequalities)
preserved all 930 examples. The two sign proofs used 25 L0 steps.
The general limit argument is written.

[Metric literature](../tools/v9/CHORD.md#study-347-scope-of-the-metric-comparison)
leaves priority open for the ordered sign result.

[Five-point signs](../tools/v9/CHORD.md#study-348-classify-all-five-point-signs)
gave 83 exact metrics and 160 proved exclusions. All 243 cases are
settled. The workspace test run passed 371 with one ignored.

[Six points](../tools/v9/SIX.md) gave 4,147 exact metrics among 32,768
strict patterns. Five-point checks missed 49 impossible patterns.
All 49 passed independent contradiction replay.

[Wick sign conditions](../tools/v9/SIX.md#study-350-test-the-wick-sign-conditions)
miss nine strict exclusions. With zeros, 84,757 candidates remain.

[Arbitrary nonzero signs](../tools/v9/SIX.md#study-351-the-first-failure-with-all-signs-nonzero)
gave 808 exact five-index witnesses. Six is the first size with
a failure in this setting. Priority remains open.

[Allowing zeros](../tools/v9/SIX.md#study-352-allow-zero-signs) gave
25,647 verified five-index examples after sign normalization.

[Direct enumeration](../tools/v9/SIX.md#study-353-a-direct-audit-of-the-threshold)
matched 404,217 five-index assignments among 14,348,907. One explicit
six-index exception passed all 256 sign tests. The contradiction
took 61 L0 steps.


### Study 355. Bound the number of exceptional weights

[Exact minors](../tools/v9/TROPICAL.md#study-355-how-few-exceptional-weights-suffice)
give 16, 30 and 96 minimal supports of sizes 6, 8 and 11.
Seven raised coordinates are necessary for a quadratic separation.
The D₁ support raises only four complementary products. Next, search
for a higher-degree certificate.

### Study 356. Separate D₁ with a quartic

[The quartic certificate](../tools/v9/TROPICAL.md#study-356-the-other-seven-exceptional-subsets)
uses 20 multiples with 26 surviving products. Replay took 21 steps.
All 40 alterations failed. Next, test all cubic combinations at
every possible minimum weight.

### Study 357. Rule out all cubic certificates for D₁

[The full degree audit](../tools/v9/TROPICAL.md#study-357-the-fourth-degree-is-necessary-for-d₁)
covered 2,432 multiples in 704 groups. D₁ gave no isolated minimum.
D₂ gave 41. The minimum degree for D₁ is four. Next, classify all
binary weights with at most seven exceptions up to symmetry.

### Study 358. Certify all binary inputs through seven ones

[Orbit enumeration](../tools/v9/TROPICAL.md#study-358-classify-binary-weights-through-seven-exceptions)
gave 82 exact polynomial lifts and two known exceptions. No smaller
binary example exists. Next, scan every binary weight vector.

### Study 359. Classify all binary weights on six indices

[All 2^32 assignments](../tools/v9/TROPICAL.md#study-359-all-binary-weights-on-six-indices)
gave 750,068 passing assignments. Exactly 747,956 have lifts in
characteristic zero. The 2,112 failures form three orbits. The
ten-entry example has a coefficient-two obstruction and a verified
lift in characteristic two. Next, audit all small characteristics.

### Study 360. Check the field dependence

[The prime audit](../tools/v9/TROPICAL.md#study-360-dependence-on-the-field)
identified 616 losses at 13 primes. The engine repaired 615. A
nine-entry orbit fails in characteristic two. There are 746,228
realizable binary assignments in that case. Next, seek a general
criterion for raising all zeros to order one.

### Study 361. Prove a lift criterion for binary weights

[One pair deletion](../tools/v9/TROPICAL.md#study-361-a-binary-lift-criterion-for-any-size)
proves that support realizability suffices for binary Wick weights.
Four symbolic expansions passed. The general proof is written.
Next, audit reproducibility and package these results.

### Study 362. Replay from a clean build

[Independent replay](../tools/v9/README.md#replay-the-two-six-index-results)
built only the verifier examples in an empty target directory. It
reproduced both classifications. Six mutation tests passed. The first
control flipped a sign unused in the 61-step proof. That proof remained
valid. The test now checks both the unchanged conclusion for the unused
sign and rejection when an active sign changes. This distinction also
applies to template reuse. Next, extract the small sets of assumptions
on which these proofs depend and measure the effect on search.

### Study 363. Extract product signs from L0 proofs

[Reused identities](../tools/v9/SIX.md#study-363-extract-product-signs-from-proof-steps)
excluded 2,759 sign patterns with zeros. All 87 mutations failed.
Sharing replay cut child CPU from 4.861 to 0.086 seconds plus
0.132 for preparation. Next, compare a direct cached search.

### Study 364. Compare two caches

[Both searches](../tools/v9/SIX.md#study-364-give-both-methods-a-cache)
excluded the same 2,759 cases. With equal replay rules, the time
ratio fell to 1.21. Next, test which surviving patterns have witnesses.

### Study 365. Use complementary coordinates

[Integer witnesses](../tools/v9/SIX.md#study-365-search-in-complementary-coordinates)
settled 78,027 cases. All 7,009 changed signs failed. Most open
cases force a zero Pfaffian. Next, search at that boundary.

### Study 366. Recover cases at a zero Pfaffian

[A linear search](../tools/v9/SIX.md#study-366-work-at-a-zero-pfaffian)
gave 2,283 witnesses. The last 12 cases require a nonzero Pfaffian.
Next, retry the first method with a larger budget on those cases.

### Study 367. Cover all six-point signs with positive edges

[The last 12 cases](../tools/v9/SIX.md#study-367-complete-the-classification-for-positive-weights)
passed. A verifier-only build reproduced all 80,322 witnesses and
2,759 exclusions with zeros after local tests. Together with the
strict cases this gives 84,469 realizable patterns. Next, audit
whether one common list of identities covers both sets of failures.

### Study 368. Audit rule overlap

[Each failure](../tools/v9/SIX.md#study-368-one-sign-rule-per-failure)
after local checks uses exactly one rule. The 29 rules have 19
equations up to overall sign and two proof forms. The workspace
run started after study 362 passed 371 tests with one ignored.
Next, add strict triangle inequalities to witness search.

### Study 369. Require a strict metric

[Triangle constraints](../tools/v9/SIX.md#study-369-require-strict-triangle-inequalities)
gave 78,024 checked witnesses with zeros. Only nine of 214 singular
groups passed. Next, vary six positive scale factors.

### Study 370. Add positive factors

[Six scale factors](../tools/v9/SIX.md#study-370-scale-the-six-points)
raised singular coverage from nine to 174 groups. Next, test how
the initial choice of columns affects the remaining cases.

### Study 371. Vary initial columns

[Rotations and reversal](../tools/v9/SIX.md#study-371-change-the-initial-columns)
gave 80,220 metric witnesses. Nine groups remain. Next, adjust
the relative step sizes for the matrix and the six scale factors.

### Study 372. Balance the two gradients

[Changing update sizes](../tools/v9/SIX.md#study-372-adjust-the-size-of-a-scale-update)
solved two more singular groups. Next, test a decreasing target margin.

### Study 373. Decrease the search margin

[Adaptive search](../tools/v9/SIX.md#study-373-decrease-the-search-margin)
solved the two remaining nonsingular groups. All five remaining
groups have three common nodes in their zero expressions. Next,
solve these equalities before optimizing the inequalities.

### Study 374. Eliminate private edges

[Exact substitution](../tools/v9/SIX.md#study-374-strict-metrics-realize-every-feasible-pattern)
settled the last five groups. Independent replay checked all 80,322
strict metrics with zeros and rejected 6,738 controls. With study 349
this proves metric existence for all 84,469 feasible patterns. A first
literature review found related sign results. Priority remains open.
Next, test whether compatible six-point witnesses extend to seven.

### Study 375. Join six-point results on seven points

[Seven exact metrics](../tools/v9/SIX.md#study-375-six-point-tests-fail-at-seven)
realize every deletion. The full pattern has a 104-step L0
contradiction. Twenty signs matter to this proof. Next, use this
proof to generate related failures and test the scope of the rule.

### Study 376. Reverse a product proof

[Component flips](../tools/v9/SIX.md#study-376-generate-sign-patterns-from-a-proof)
gave 131,072 assignments. Three passed all deletion checks. Both
additional examples change an unused sign. Next, enumerate compatible
deletions independently of the seed and measure coverage of the rule.

### Study 377. Measure one proof method across seven points

[The join](../tools/v9/SIX.md#study-377-scan-all-strict-seven-point-patterns-by-deletion)
found 43,563,380 compatible strict patterns. Replay established 490
failures in 38 symmetry groups. Next, test the relations indexed by
triples in place of single rows.

### Study 378. Verify the count by prefixes

[Independent enumeration](../tools/v9/SIX.md#study-378-use-triples-and-independently-count-compatible-deletions)
confirmed 43,563,380 locally feasible patterns. A triple test
excluded 74,711 including all 490 row failures. Next, check whether
linear combinations force more signs than individual relations.

### Study 379. Test linear sign deductions

[Adding rows](../tools/v9/SIX.md#study-379-test-linear-combinations-on-strict-four-point-signs)
gave no extra forced signs. Next, check if each undecided sign occurs.

### Study 380. Test existence at zero

[Fixed slopes](../tools/v9/SIX.md#study-380-try-a-zero-full-pfaffian)
gave 1,262 witnesses with F zero. The metric run covered only 779.
Next, transfer edge elimination from four to six indices.

### Study 381. Solve for one edge

[Projection and elimination](../tools/v9/SIX.md#study-381-eliminate-a-full-pfaffian)
covered 1,262 of 1,266 cases by strict metrics. Mask 16350 also
admits positive weights. Next, search for a polynomial sign proof
for 1540, including products of multiple four-point expressions.

### Study 382. Search degree-six products

[Seven positive terms](../tools/v9/SIX.md#study-382-a-sign-proof-of-degree-six)
give −F times three edges. The two proofs passed 50 steps each.
All 30 controls failed. Next, finish the sign table by perturbation.

### Study 383. Complete six-point full signs

[Replay](../tools/v9/SIX.md#study-383-complete-the-full-sign-list-for-strict-four-point-signs)
accepted 6,675 full patterns. Of these, 6,671 have strict metrics.
Next, examine the remaining two masks with F zero or positive.

### Study 384. Try direct optimization and cubic products

[The margin probe](../tools/v9/SIX.md#study-384-test-a-metric-margin-and-cubic-products)
found no exact witness. A cubic search found no proof. Next, derive
linear consequences of negative four-point signs.

### Study 385. Add three linear inequalities

[Negative Q](../tools/v9/SIX.md#study-385-add-consequences-of-a-failed-ptolemy-inequality)
forces three strict linear inequalities. The larger cubic search
still found no proof. Next, try a fourth-degree positive sum.

### Study 386. Test degree four

[The first large program](../tools/v9/SIX.md#study-386-test-degree-four-products)
timed out. No proof passed. Next, check which signs are necessary.

### Study 387. Relax the positive signs

[Mask 8128](../tools/v9/SIX.md#study-387-relax-the-sign-requirements)
has all three negative signs of 16350 and a strict metric with
F positive. Next, apply the degree-six sign rule on seven points.

### Study 388. Transfer the new sign rule

[Anchoring one deletion](../tools/v9/SIX.md#study-388-use-the-degree-six-proof-in-a-larger-problem)
gave 40 extra failures. Next, verify the total on the full domain.

### Study 389. Count sign transfer

[Independent enumeration](../tools/v9/SIX.md#study-389-count-the-gain-by-independent-enumeration)
gave 280 extra failures in 21 symmetry groups. All pass a Wick
extension. Next, check the longer metric search and its support.

### Study 390. Change coordinates

[The large search](../tools/v9/SIX.md#study-390-change-coordinates-after-the-large-search-failed)
found no proof. Pair the nodes using the three negative signs.
Next, express the target in differences within those pairs.

### Study 391. Reduce the metric inequality to column choices

[A trilinear bound](../tools/v9/SIX.md#study-391-reduce-the-inequality-to-five-choices-per-column)
reduces to five choices per column. A symbolic pilot gave no
negative coefficients. Next, replay all substitutions on the edges.

### Study 392. Close the four strict metric cases

[Two rotated proofs](../tools/v9/SIX.md#study-392-close-the-four-metric-cases)
passed 3,440 steps each. All 14 controls failed. Exactly 6,671
of 6,675 full sign patterns occur for strict metrics. The proof
design used manual analysis. Next, automate discovery of the
column decomposition on other sets of affine inequalities.

### Study 393. Infer the columns

[Intersection search](../tools/v9/SIX.md#study-393-discover-the-five-columns-from-the-inequalities)
recovered the five directions without a stored list. Both proofs
passed again. Next, transfer this operation to other polygons.

### Study 394. Transfer to open polygons

[Full vertex expansion](../tools/v9/POLYGON.md#study-394-transfer-the-column-proof-to-other-polygons)
passed 11 bounds. One proof missed a constant denominator. Next,
apply the same rational normalization as the verifier.

### Study 395. Normalize the certificate

[Constant denominators](../tools/v9/POLYGON.md#study-395-account-for-constant-denominators)
gave 12 bounds. All 48 damaged certificates failed. Six unsupported
inputs gave no proposal. Next, share proof steps on sparse graphs.

### Study 396. Share proofs up to a constant

[Residual reuse](../tools/v9/POLYGON.md#study-396-reuse-a-bound-after-adding-a-constant)
cut median child CPU from 0.174 to 0.0434 seconds for two chains.
The 16-point proof used 1,739 steps. Next, test a four-link formula
with a repeating extremal sequence and exact block bounds.

### Study 397. Infer a law from a sharp closed walk

[Eleven block laws](../tools/v9/POLYGON.md#study-397-a-four-link-formula-for-every-length)
passed. For the pentagon, every four links subtract 24 from the
infimum. All six endpoint corrections broke the strategy. Next,
retain the endpoint in the recurrence.

### Study 398. Retain the endpoint

[Translated cost vectors](../tools/v9/POLYGON.md#study-398-retain-the-endpoint)
handled all 18 tasks. All 72 controls failed. Next, vary the
cut of the pentagon and infer an exact parameter law.

### Study 399. Vary the cut

[One law](../tools/v9/POLYGON.md#study-399-a-moving-side) covers the
whole interval. The best cycle changes at 4/3 and the best four-link
path changes at 2. All 28 controls failed. The length thresholds
14 and 19 can be loose. Next, find the last failure in each interval.

### Study 400. Find the earliest uniform start

[Exact recurrence tables](../tools/v9/POLYGON.md#study-400-earliest-uniform-start)
give starts 8, 8 and 0. Both early intervals fail at length 7 at
their common end. All 25 controls failed. Next, test the shared
vertex requirement on asymmetric inputs.

### Study 401. Test asymmetric polygons

[306 of 320](../tools/v9/POLYGON.md#study-401-test-the-common-vertex)
passed. Case 240 suggests a gap of 3 at four links. Next, verify
the gap and search with both endpoints fixed.

### Study 402. Fix both endpoints

[All 320 cases](../tools/v9/POLYGON.md#study-402-keep-both-endpoints)
passed. The four-link gap is 3. All 320 wrong increments and
640 later repeats failed the first-repeat check. Next, measure
reuse after translation.

### Study 403. Reuse after translation

[313 parent proofs](../tools/v9/POLYGON.md#study-403-reuse-after-translation)
covered 10,240 related tasks. Combined CPU fell from 0.23179 to
0.05511 seconds. All 1,280 controls failed. Next, check the scope
of known results on determinant walks and repeating matrix powers.

### Study 404. Prior work on walk costs

[The search](../tools/v9/POLYGON.md#study-404-literature-scope)
found related polygon dynamics and established matrix results.
Priority for the specific table is open. Next, test two nearly
equal square cycles for a long delay.

### Study 405. Force a late switch

[Two squares](../tools/v9/POLYGON.md#study-405-a-delay-with-eight-vertices)
force a start after 4k−2 for every positive k. Three 1,258-step
algebra checks passed. All 33 controls failed. The walk argument
is written. Next, try two triangles and check endpoint constraints.

### Study 406. Six vertices suffice

[Four hexagon certificates](../tools/v9/POLYGON.md#study-406-six-vertices-suffice)
passed. Five failed and one input produced none. They give one
construction with no uniform start. Next, bound the start for
at most five vertices by removing closed subwalks.

### Study 407. Bound smaller polygons

[The first-visit reduction](../tools/v9/POLYGON.md#study-407-the-cutoff-is-six)
gives a uniform start by length 20 through five vertices. At six
there is no such bound. Eight count controls failed. The workspace
run started at study 399 passed 371 tests with one ignored. Next,
audit the cutoff against prior results on matrix powers.

### Study 408. Find a sharp fixed-end example

[Published matrix bounds and four pentagons](../tools/v9/POLYGON.md#study-408-a-sharp-fixed-end-bound)
give a sharp uniform start of 17 for simultaneous fixed endpoints
through five vertices. Free endpoints require at least 16. Next,
close the one-link gap by checking cycle lengths.

### Study 409. Close the one-link gap

[Cycle removal](../tools/v9/POLYGON.md#study-409-sharp-starts-of-16-and-17)
passed all 178 length lists at 16 and failed two at 15. Free and
fixed bounds are sharp at 16 and 17. The proof also gives an
elementary fixed-end bound. Next, audit the finite certificate
coverage and run isolated replay of the whole polygon series.

### Study 410. Bind the sharp examples to their coordinates

[Clean replay](../tools/v9/POLYGON.md#study-410-clean-replay)
passed all 13 polygon readers. The Rust geometry check rejected 24
additional changes. Next, add vertices to the six-point construction
while keeping its strict loss bounds.

### Study 411. Add any number of vertices

[Midpoint bounds](../tools/v9/POLYGON.md#study-411-every-size-from-six-onward)
passed on 24 sides. All 48 invalid records failed. Direct walks
passed 18 tests through 50 vertices. Next, find the sharp starts
for triangles and quadrilaterals.

### Study 412. Sharp starts for each size

[The full table](../tools/v9/POLYGON.md#study-412-sharp-starts-by-polygon-size)
gives free starts 1, 9 and 16, and fixed starts 1, 10 and 17.
All 74 quadrilateral length lists passed at 9. Two failed at 8.
Next, review the full claim against published results and test
the proof bundle again.

### Study 413. Review the full polygon table

[Source review](../tools/v9/POLYGON.md#study-413-review-the-table)
left priority open. All 14 readers passed clean replay. Next,
return to series row 138 and test a new route from the beta integrals.

### Study 414. Reduce the beta weights

[Polynomial reduction](../tools/v9/BETA_PAIR.md#study-414-reduce-the-polynomial-weight)
passed 266 checks after correction of a sign. There were 176 zero
residuals. Row 138 retains both terms. Next, try quadratic endpoint
expressions for odd powers.

### Study 415. Learn the alternating quadratic primitive

[Eight odd orders](../tools/v9/BETA_PAIR.md#study-415-a-quadratic-primitive-for-odd-powers)
gave one telescoping identity. All 88 controls failed. Even orders
cannot satisfy the polynomial identity. Next, evaluate both
remaining moments at the endpoint 1 for d=2.

### Study 416. Evaluate both endpoint integrals

[At one](../tools/v9/BETA_PAIR.md#study-416-evaluate-the-endpoint-at-one)
the two moments sum to 7ζ(3). All 55 records passed. The reader
rejected 275 changes. Row 138 now needs a relation between 1/2
and 1. Next, check for a rational change of variable preserving
the differential equation.

### Study 417. Test a direct variable change

[Eight symmetries](../tools/v9/BETA_PAIR.md#study-417-a-direct-change-of-variable-fails)
move 1/2 to eight ordinary points. None reaches 1. All 24 controls
failed. Next, test the reciprocal map on the forced equation.

### Study 418. Pair the series with a shifted companion

[The mixed identity](../tools/v9/BETA_PAIR.md#study-418-pair-two-different-series)
worked at 16 orders and 576 exact coefficient checks. It leaves
one unknown companion integral. Next, use negative integral shifts
to generate finite identities and test whether they reduce work.

### Study 419. Handle a zero denominator

[Finite coefficient reuse](../tools/v9/BETA_PAIR.md#study-419-recover-a-coefficient-at-a-zero-denominator)
matched 1,040 coefficients. CPU including replay fell from
1.98485 to 0.13229 seconds. All 68 controls failed. Next,
test automatic recognition of the same cancellation under
changes in the two coefficient sequences.

### Study 420. Search for reflected steps

[12 of 4,950 pairs](../tools/v9/BETA_PAIR.md#study-420-detect-reflected-step-polynomials)
matched. All 60 changes failed. Row 138 had none. Next, remove
trivial matches and construct reflected partners from the input.

### Study 421. Correct the reflected denominator

[The index audit](../tools/v9/BETA_PAIR.md#study-421-check-both-divisions-and-generate-partners)
invalidated all 12 matches from study 420. Correcting both
implementations gave 21 equivalent matches and 99 generated
partners. Row 96 required a later start. All 402 altered records
failed. Next, reduce the partner for row 138 to beta moments.

### Study 422. Reduce the partner of row 138

[Two neighboring poles](../tools/v9/BETA_PAIR.md#study-422-remove-two-neighboring-poles)
gave 90 fits and 750 exclusions. All 270 changes failed. The
partner reduces to two basic moments. Next, check the full
convolution for an independent constraint.

### Study 423. Check independence before credit

[Two L0 identities](../tools/v9/BETA_PAIR.md#study-423-does-the-partner-constrain-row-138)
reduce the reflected equation to three known telescoping sums.
All 14 controls failed. Row 138 stays numeric. Next, test the
joint fit on related tasks with no hand-selected coefficients.

### Study 424. Transfer a cancellation

[Reuse of the two-series term](../tools/v9/BETA_PAIR.md#study-424-transfer-the-cancellation)
raised coverage from 5 to 25 in 25 trials. All 25 controls failed.
Next, test the learned weights symbolically and account for the
remaining single sum.

### Study 425. Remove the sample restrictions

[Six polynomial identities](../tools/v9/BETA_PAIR.md#study-425-a-cancellation-independent-of-the-power)
show why the reflected sum cancels for all positive weights and
integer powers from two onward. All 18 controls failed. Next,
package the beta studies and audit the independent checks.

### Study 426. Guard divisions before simplification

[The joint reader](../tools/v9/BETA_PAIR.md#study-426-check-the-original-domain)
accepted an expression undefined at zero. Checking the original
divisors fixed it. All 12 beta readers and the catalog passed a clean
build. Next, audit the proof steps for finite operations.

### Study 427. Test proof terms on public operations

[All 40 laws](../tools/v9/OPERATION_AUDIT.md) passed. Removing or
adding a selected term and adding a change invisible on the diagonal
failed 120 times. The checker supplies the arguments. Next, test
whether search can recover a proof operation from verified examples.

### Study 428. Learn local graph rules

[All 114 rules](../tools/v9/STAR.md) passed with 33,729 observations.
The parity pairs show why smaller stars can fail. The learner stops
too early on a full cube. Next, test the limit and reduce query cost.

### Study 429. Ask for observations on demand

[Adaptive requests](../tools/v9/STAR.md#study-429-ask-only-for-missing-observations)
fell from 32,713 to 6,419 on 100 inputs. All 21 parity and full
tables needed every allowed query in this run. Next, group pairs.

### Study 430. Replace individual pair checks

[Equality in a counting bound](../tools/v9/STAR.md#study-430-test-many-pairs-at-once)
reduced additional queries from 2,600 to 393. The 25-label grid
attained the lower bound. Next, allow several missing labels per row.

### Study 431. Recover rules with several missing labels

[Subset inversion](../tools/v9/STAR.md#study-431-allow-several-missing-labels)
recovered all 48 rules. Block coverage is necessary and sufficient
with all small questions supplied. Next, test whether all those
small questions are necessary.

### Study 432. Classify complete query layers

[The layer criterion](../tools/v9/STAR.md#study-432-exactly-which-complete-layers-work)
agreed with all 7,172 finite tests. The rank part has a published
precedent. Extra states require a separate positive certificate.
Next, compare costs with a bound on query size.

### Study 433. Optimize complete layers

[The cost formula](../tools/v9/STAR.md#study-433-minimum-cost-for-complete-layers)
matched 120 size limits. On 24 larger designs partial blocks used
467 extra queries against 3,358 for the best layers. Next, test the
absolute lower bound with no query on all labels.

### Study 434. Reach the absolute lower bound

[Balanced groups](../tools/v9/STAR.md#study-434-attain-the-absolute-bound-without-a-full-query)
give m+2 queries of width at most ceil(2m/3) for m≥14 at t=1.
The checker passed 47 sizes. Next, test smaller blocks.

### Study 435. Lower the maximum width

[Seven large blocks](../tools/v9/STAR.md#study-435-seven-large-blocks)
cut the largest query at 60 labels from 40 to 27. All 19 designs
kept the minimum count. Next, scale the construction with the width.

### Study 436. A square root width argument

[The written construction](../tools/v9/STAR_WIDTH.md) uses m+2
questions of width O(sqrt(m)) for one missing label per state.
Pair coverage gives the matching order. It uses large constants.
Next, check the estimates and the scope of earlier results.

### Study 437. Review the width question

[Prior work](../tools/v9/STAR_REVIEW.md) covers the layer rank,
coverage functions, hypergraph queries and nonnegative recovery.
Priority for the simultaneous count and width bound is open.
Next, check the constants in the probability estimates.

### Study 438. Optimize the proof constants

[The verifier rejected the first optimum](../tools/v9/STAR_WIDTH.md#study-438-check-the-numerical-margins)
of 107,528. Allowing a smaller pool gave 95,200 under the same
sufficient inequalities. Next, replay the graph package in isolation.

### Study 439. Clean graph replay

[Eight runs](../tools/v9/replay_star.sh) passed from an empty target
directory with no discovery binaries. They rejected 15,010 changes.
The final pair reader also checks for a missing grid whenever a
suitable prime exists. It passed again. The workspace test run gave
371 passes and one ignored test. The joint reader test passed separately.
Next, recover separating weights from the query masks alone.

### Study 440. Recover a proof without the design labels

[All 66 anonymous designs](../tools/v9/STAR_DUAL.md) passed.
A single edit preserved 16 and broke 50. Of the 50, 47 required
two extra states in the returned collision. Next, use the signed
proof to search for smaller questions.

### Study 441. Screen deletions with a shared inverse

[All 3,607 widest deletions](../tools/v9/STAR_DUAL.md#study-441-reuse-the-separating-sum-after-a-deletion)
failed. Screening all 925 edits in ten designs took 0.08856
against 0.97703 CPU seconds. Next, include the collision proofs.

### Study 442. Time proof generation and replay together

[Reuse with collisions](../tools/v9/STAR_DUAL.md#study-442-include-every-collision)
took 0.31581 CPU seconds against 2.37479. The two arms produced
identical proofs. Next, clear repeated denominators in replay.

### Study 443. Replay signed changes with one integer scale

[All 925 certificates](../tools/v9/STAR_DUAL.md#study-443-clear-denominators-once-in-the-checker)
were unchanged. With the same verifier in both arms the median CPU
ratio rose to 12.62. Next, test how many proof templates can be
identified by a replayable record.

### Study 444. Package a repeat test per proof operation

[The fresh replay](../tools/v9/TEMPLATES.md) covered 43 interfaces
in 31 reviewed operations. Five mixed proof paths received additional
same-branch checks. Two broader mergers would give 29. This is a
method inventory. Next, audit how a transfer experiment can separate
learning from a shared generator.

### Study 445. Review the transfer unit

[The learned step](../tools/v9/TEMPLATES.md#study-445-test-independence-at-the-learned-step)
is shared across the star designs. Count no additional independent
groups. The common journal lacks star evidence. Next, integrate it.

### Study 446. Restart graph discovery

[Journal replay](../tools/v9/STAR_DUAL.md#study-446-restart-a-graph-search)
matched all 132 earlier certificates after a restart. The standalone
archive test build lacked OpenBLAS. The workspace build supplied it.
The restart and corruption test passed. Next, generate children from
verified parent records and compare with fresh search.

### Study 447. Generate children from saved proofs

[All 925 updates](../tools/v9/STAR_DUAL.md#study-447-reuse-the-parent-proof-in-the-journal)
matched fresh search and the saved certificates. Eight designs still
work. Next, use them as parents and check for repeated descendants.

### Study 448. Follow successful edits

[Six rounds](../tools/v9/STAR_DUAL.md#study-448-follow-successful-deletions)
gave 125 positive children. One case exhausted the budget in round
seven. Next, check whether the search also misses paths through failures.

### Study 449. Pair the failed edits

[Two deletions](../tools/v9/STAR_DUAL.md#study-449-combine-two-failures)
restored recovery in 15 of 42,518 cases. Each first edit failed.
Next, reserve a reverse search within the same budget for study 448.

### Study 450. Recover the last collision

[Reverse search](../tools/v9/STAR_DUAL.md#study-450-reverse-the-search-before-the-budget-runs-out)
closed all 18 rounds with 492 proved children and 51,188 disproved.
Next, test two failed edits in the main engine.

### Study 451. Learn from both failed attempts

[The Rust search](../tools/v9/STAR_DUAL.md#study-451-use-failed-siblings-in-the-engine)
matched all 13,853 direct certificates. 500 updates required fallback.
Next, find a smaller instance to explain why repairs work.

### Study 452. Find the smallest repair

[Five labels](../tools/v9/STAR_MINIMUM.md) suffice. No smaller case
worked. The cyclic search failed. Exhaustive search found 480 labelled
repairs at five. A written extension covers all larger sizes. Clean
replay passed 448 examples. Next, check related work.

### Study 453. Check related recovery problems

[Prior work](../tools/v9/STAR_MINIMUM.md#study-453-check-related-work)
covers coverage extension and nonnegative uniqueness. Priority for
the deletion threshold remains open. Next, use the rank condition in
the small example to update a question with zero proof weight.

### Study 454. Learn a replacement rule

[All 8,052 predictions](../tools/v9/STAR_MINIMUM.md#study-454-learn-a-replacement-rule-from-one-failure)
matched direct search. The method uses one positive proof and one
collision. Next, bound the failure rate over all possible replacements.

### Study 455. Bound the failure rate

[At most three eighths](../tools/v9/STAR_MINIMUM.md#study-455-at-most-three-replacements-in-eight-fail)
of all replacements fail for a zero-weight question. The argument
uses a classical concentration bound. Exact replay passed 111 counts
and rejected 444 corrupted inputs. Next, audit the number of distinct
parameter families separately from proof operations.

### Study 456. Count symbolic families separately

[The first audit](../tools/v9/FAMILIES.md) groups 40 bivariate laws
into ten source operations. Ten observation systems count once.
With the four-point rule, moving polygon and five cancellation
constructions this gives 18 candidates. Three mergers give 15.
Next, add finite sums with variable upper limits and proof of
both endpoints.

### Study 457. Prove recurrences at every length

[Finite sums](../tools/v9/FINITE_SUM.md) gave 26 proofs and ten
unknowns. Two different summands gave the same sequence. All 104
mutations failed. Next, investigate leading cancellation in the
boundary polynomial where the fit fails.

### Study 458. Repair two finite sum boundaries

[The second leading term](../tools/v9/FINITE_SUM.md#study-458-two-missing-boundaries)
can cancel too. Another fit needed multiplication by n. This raised
coverage to 28 of 36. Next, correct the reader's degree in n.

### Study 459. Include both factors in the degree

[The corrected grid](../tools/v9/FINITE_SUM.md#study-459-correct-the-degree-bound)
accepted both bundles and rejected 216 edits. No stored verdict
changed. Next, replace the fixed weight by a real parameter.

### Study 460. Prove an identity in the weight

[The interpolation check](../tools/v9/FINITE_SUM.md#study-460-one-proof-for-every-real-weight)
gave eight laws for every real weight. Four fits remain open. All
24 mutations failed. Next, check for substitutions between the laws.

### Study 461. Find equivalent weighted sums

[Four verified changes of variable](../tools/v9/FINITE_SUM.md#study-461-recognize-the-same-sum-after-a-change-of-variable)
link one pair of sums. The identity follows from Pfaff's formula.
The independent build replayed all four finite-sum studies. Next,
measure whether a proved polynomial family can replace repeated
search at weights where the fixed fit failed.

### Study 462. Use a general law at fixed weights

[Reuse](../tools/v9/FINITE_SUM.md#study-462-compare-fixed-proofs-with-reuse)
matched 128 fresh decisions in 0.754 versus 5.254 CPU seconds.
It also resolved a zero-tail specialization that the fixed fit
missed. Next, strengthen the baseline and repeat the comparison.

### Study 463. Improve direct search

[Integer elimination](../tools/v9/FINITE_SUM.md#study-463-reduce-the-cost-of-direct-search)
gave the same results on 192 matrix controls and all 128 paired
problems. The measured reuse factor fell to 3.75. Next, increase
the fit order and degree within the original checker limits.

### Study 464. Increase the order of the candidate recurrence

[Four of eight](../tools/v9/FINITE_SUM.md#study-464-increase-the-search-order)
remaining fixed fits passed. One of the others has a separate
specialization. Next, learn nonconstant leading columns by solving
for a relative scale at each node.

### Study 465. Fit the scale at each node

[Variable leading columns](../tools/v9/FINITE_SUM.md#study-465-let-the-leading-column-depend-on-the-weight)
recovered three of four remaining triples. A sign proof covers z≥2.
Next, extract a direct certificate at z=−1 and replay it separately.

### Study 466. Test negative weights directly

[All 24 extracted proofs](../tools/v9/FINITE_SUM.md#study-466-extract-a-proof-outside-the-uniform-sign-interval)
passed the fixed checker. One settled the alternating fourth power.
Next, try a state of moments for the remaining two fifth powers.

### Summary of studies 354 through 466

[Studies 245–353](#summary-of-studies-245-through-353)
record the earlier experiments. [Chain inequalities](../tools/v9/CHORD.md)
led from 32 small examples to a rule for arbitrary weights. At 16
points 91 equations imply all 1,820. Each inequality can fail alone.
The checker accepted 930 examples with strict triangle inequalities.

[Six-point signs](../tools/v9/SIX.md) gave 4,147 exact metrics among
32,768 strict patterns. Five-point tests missed 49 impossibilities.
Nine also pass the Wick sign tests. All five-index assignments
were checked, including zeros. The first failure occurs at six.

[The tropical counterexample](../tools/v9/TROPICAL.md) passes all 76
Wick tests and fails the sum of two equations. This disproves
the equality in Rincón’s Conjecture 4.8. It uses a known example
from Noble and Williams. Priority for the short proof is open.

[Binary weights](../tools/v9/TROPICAL.md#study-359-all-binary-weights-on-six-indices)
gave 750,068 passing assignments. In characteristic zero 747,956
are realizable. The [field audit](../tools/v9/TROPICAL.md#study-360-dependence-on-the-field)
found 746,228 in characteristic two. A [general criterion](../tools/v9/TROPICAL.md#study-361-a-binary-lift-criterion-for-any-size)
reduces binary realizability to the support.

[Proof extraction](../tools/v9/SIX.md#study-368-one-sign-rule-per-failure)
gave 29 rules from strict cases. They excluded 2,759 cases with
zeros. With caching, reuse took 0.212 CPU seconds and direct search
took 0.258. The rules use 19 equations in two proof forms.

[All six-point signs](../tools/v9/SIX.md#study-374-strict-metrics-realize-every-feasible-pattern)
gave 84,469 feasible patterns among 14,348,907. Every feasible
pattern has a strict integer metric. The Wick test allowed 288
more. Independent replay passed. Literature priority remains open.

[Full signs on six points](../tools/v9/SIX.md#study-392-close-the-four-metric-cases)
gave 6,675 feasible patterns when all four-point signs are strict.
Exactly 6,671 occur for strict metrics. The proof used manual
analysis and two 3,440-step L0 certificates. Priority remains open.

[Six-to-seven transfer](../tools/v9/SIX.md#study-389-count-the-gain-by-independent-enumeration)
raised exclusions from 74,711 to 74,991 among 43,563,380 patterns
that pass every six-point check. The extra 280 cases pass every
Wick test for at least one choice of the missing signs.

[Polygon chains](../tools/v9/POLYGON.md) grew out of the six-point proof.
[Moving one side](../tools/v9/POLYGON.md#study-399-a-moving-side)
gave a law for all cuts. Tracking both endpoints solved 320 of
320 public examples. [Reuse after translation](../tools/v9/POLYGON.md#study-403-reuse-after-translation)
cut combined search and replay CPU by a factor of 4.21.

[Sharp starts by size](../tools/v9/POLYGON.md#study-412-sharp-starts-by-polygon-size)
give free starts 1, 9 and 16 for three, four and five vertices.
The corresponding fixed starts are 1, 10 and 17.
[Every size from six onward](../tools/v9/POLYGON.md#study-411-every-size-from-six-onward)
allows arbitrarily late starts. The algebra and finite cases
passed independent checks. The general walk arguments are written.
[Prior work](../tools/v9/POLYGON.md#study-408-a-sharp-fixed-end-bound)
gives the fixed-end upper bound. Priority remains open.

[Review and clean replay](../tools/v9/POLYGON.md#study-413-review-the-table) covered all 14 readers.

[Beta moments](../tools/v9/BETA_PAIR.md) reduced row 138 to two integrals.
At one they sum to 7ζ(3). The value at one half remains open.
The first reflection test had an index error. The corrected search
found 21 equivalent matches and generated 99 partners.
[Six identities](../tools/v9/BETA_PAIR.md#study-425-a-cancellation-independent-of-the-power)
explain why the proposed relation cancels for all tested powers and weights.
[Clean replay](../tools/v9/BETA_PAIR.md#study-426-check-the-original-domain)
passed all 12 readers after a fix for hidden division by zero.

[Proof term audit](../tools/v9/OPERATION_AUDIT.md) rejected 120 edits across 40 laws.
The verifier supplies the proof steps.

[Local graph rules](../tools/v9/STAR.md) were recovered in 114 cases.
[Adaptive requests](../tools/v9/STAR.md#study-429-ask-only-for-missing-observations)
fell from 32,713 to 6,419 on 100 cases.
[Layer tests](../tools/v9/STAR.md#study-432-exactly-which-complete-layers-work)
classified 7,172 cases. At 60 labels the [seven-block design](../tools/v9/STAR.md#study-435-seven-large-blocks)
needs 62 questions. The largest question uses 27 labels.

[Square root width](../tools/v9/STAR_WIDTH.md) has a written argument.
[Prior work](../tools/v9/STAR_REVIEW.md) covers the rank and recovery
methods. Priority remains open. [Clean replay](../tools/v9/replay_star.sh)
rejected 15,010 changes. It checks the finite cases and numerical
bounds. The probability argument still needs independent verification.

[Anonymous designs](../tools/v9/STAR_DUAL.md) gave 66 verified proofs.
After one edit 16 passed and 50 failed. [Full replay](../tools/v9/STAR_DUAL.md#study-443-clear-denominators-once-in-the-checker)
of 925 edits took 0.178 CPU seconds with reuse against 2.246 from
scratch. Both arms returned identical certificates.

[Dependency review](../tools/v9/TEMPLATES.md#study-445-test-independence-at-the-learned-step) found one shared update across all ten sizes.

[Journal replay](../tools/v9/STAR_DUAL.md#study-450-reverse-the-search-before-the-budget-runs-out)
closed 18 rounds with 492 proved children and 51,188 disproved.
Reverse order fixed one timeout. The [repair search](../tools/v9/STAR_DUAL.md#study-451-use-failed-siblings-in-the-engine)
found 15 designs where either single edit fails and both together work.
It used fresh search for 500 of 13,853 jobs.

[Five labels](../tools/v9/STAR_MINIMUM.md) are necessary and sufficient
for this effect to occur. The checker covered the lower bound and 448
examples. The general construction is written. Priority remains open.

[One proof and one failure](../tools/v9/STAR_MINIMUM.md#study-454-learn-a-replacement-rule-from-one-failure) predicted all 8,052 remaining replacements on six related designs.

[The sharp bound](../tools/v9/STAR_MINIMUM.md#study-455-at-most-three-replacements-in-eight-fail) is 3/8 failures for a zero-weight question. The general proof is written. Replay checked 111 counts.

[The family audit](../tools/v9/FAMILIES.md) lists 18 candidates. Three broader mergers give 15.

[Finite sums](../tools/v9/FINITE_SUM.md) gave 28 proofs and eight unknowns after two fixes. The corrected degree check accepted both bundles. Two summands give one sequence.

[Eight recurrences](../tools/v9/FINITE_SUM.md#study-460-one-proof-for-every-real-weight) now hold at every real weight. Four fits remain open.

[Four maps](../tools/v9/FINITE_SUM.md#study-461-recognize-the-same-sum-after-a-change-of-variable) link two laws through the known Pfaff identity.

[Specialization](../tools/v9/FINITE_SUM.md#study-462-compare-fixed-proofs-with-reuse) resolved a zero tail. All 128 public comparisons passed.

[A stronger baseline](../tools/v9/FINITE_SUM.md#study-463-reduce-the-cost-of-direct-search) reduced the measured gain from 6.97 to 3.75.

[Larger fits](../tools/v9/FINITE_SUM.md#study-464-increase-the-search-order) added four fixed proofs. Three inputs still lack a proof.

[Variable leading coefficients](../tools/v9/FINITE_SUM.md#study-465-let-the-leading-column-depend-on-the-weight) gave three more identities. Forward prediction is proved for weights at least two.

[Negative weights](../tools/v9/FINITE_SUM.md#study-466-extract-a-proof-outside-the-uniform-sign-interval) gave 24 direct proofs. Only two fifth powers lack a scalar proof.

### Study 467. Learn several moments together

[Moment updates](../tools/v9/FINITE_SUM.md#study-467-recover-the-whole-moment-state)
covered both remaining fifth powers. All eight state proofs passed.
The reader rejected 80 edits. Next, infer the coefficients from
earlier proofs and predict the later powers.

### Study 468. Recover two coefficient ratios

[Four parent powers](../tools/v9/FINITE_SUM.md#study-468-learn-two-coefficient-ratios)
gave both coefficient rules. Three were insufficient. Predictions
matched all four later fits. Next, include training cost.

### Study 469. Include parent generation and check priority

[Six pairs](../tools/v9/FINITE_SUM.md#study-469-include-training-and-identify-the-identity)
gave median CPU 0.641 versus 0.041 seconds. The underlying identity
is classical. Next, put the checked updates and recovered rule into
the common journal so that new powers can use verified parents.

### Study 470. Rebuild the rule on restart

[Journal replay](../tools/v9/FINITE_SUM.md#study-470-resume-a-moment-search)
confirmed three initial fits, one fallback and four transfers.
All three corruptions failed. Next, find the minimum number of
consecutive moments that can recover each new sum.

### Study 471. Minimum number of moments

[Exact fits and lower bounds](../tools/v9/FINITE_SUM.md#study-471-minimum-number-of-moments)
passed for 648 targets. All 263 damaged records failed. A written
argument gives the minimum for every length in this update form.
Next, allow negative weights and find the shortest combination.

### Study 472. Signed combinations

[Signed updates](../tools/v9/FINITE_SUM.md#study-472-shortest-signed-combination)
gave 910 exact relations. All 5,704 smaller sets failed by rank.
A written proof predicts alternating signs for every shortest
relation. Next, generate arbitrary sets from the checked basis.

### Study 473. Generate from a basis

[All 5,046 shortest relations](../tools/v9/FINITE_SUM.md#study-473-generate-shortest-relations-from-a-basis)
matched separate fits and had alternating signs. All 672 damaged
bundles failed. Next, check which relations extend to all lengths.

### Study 474. Transfer across lengths

[Scaling](../tools/v9/FINITE_SUM.md#study-474-which-updates-work-at-all-lengths)
extended 3,835 updates. Another 1,211 failed. The exact boundary
was n ≥ a+c−1. Next, test linear dependence among the 466 triples.

### Study 475. Add missing boundary cases and check rank

[The first audit failed](../tools/v9/FINITE_SUM.md#study-475-reduce-the-scaled-rules)
because the initial range omitted n=2c. The 28 additional spaces
gave 462 relations and no extra normalized laws. The 466 triples
need only 28 basis rows across seven powers. Count one family.
Next, review earlier symbolic proofs for other source constructions.

### Study 476. Add symbolic sources to the family audit

[The audit](../tools/v9/FAMILIES.md#study-476-audit-symbolic-series-and-affine-implications)
replayed three series constructions and 163 implications over real
inputs. All exchanged series proofs and 163 deletions failed.
The count is 26 candidates or 19 after broader mergers. Next,
test the earlier ordering policy on fresh isolated witness groups.

### Study 477. Fresh transfer of witness search

[The frozen test](../tools/v9/evaluation/independent/RESULTS.md)
gave 43/60 with feedback, 18 with binary replies and 14 with
random order. The independent reader agreed on all 84,330
candidate decisions. Hamming beat Edit after broad grouping.
Next, measure the effect of frequent solutions and tied failures.

### Study 478. Count solutions and ties

[Random order](../tools/v9/evaluation/independent/RESULTS.md#study-478-when-do-the-scores-stop-helping)
had 17.70 expected wins. Antichains had 1,623 solutions. The moment
search had 357 ties at its current best. Next, vary the treatment
of ties without changing scores on these public cases.

### Study 479. Tie policies

[Restart](../tools/v9/evaluation/independent/RESULTS.md#study-479-change-the-response-to-ties)
increased public wins from 43 to 44. It still solved one of five
moment tasks. Next, compare exact residual scores and test whether
a learned model can recover the constraints.

### Study 480. Recover the score polynomial

[Squared errors](../tools/v9/evaluation/independent/RESULTS.md#study-480-use-the-size-of-all-three-errors)
gave five public wins for Edit at cost 174. Exact interpolation
cost 80. Reuse cost 40. All 150 mutations failed. Next, use the
recovered distance to distinguish the possible solutions.

### Study 481. Resolve moment images by distance

[Probe search](../tools/v9/evaluation/independent/RESULTS.md#study-481-minimum-number-of-distance-probes)
gave one measurement at width one and two through width 24.
A fixed second probe failed at width 22. Next, use a moving pair
and prove the bound for arbitrary widths.

### Study 482. Classify one-probe boxes

[The boundary](../tools/v9/evaluation/independent/DIMENSION.md)
has last successful lengths 14, 2, 2 and 1 at widths 1 through 4.
The written two-probe argument covers all sizes. All 267 damaged
records failed. Next, replay its algebra in the L0 kernel.

### Study 483. Verify the field steps

[Ten L0 proofs](../tools/v9/evaluation/independent/DIMENSION.md#study-483-replay-the-field-arguments)
used 40 steps. Ten false conclusions failed. Integer divisibility
and the sum over arbitrary length remain written. Next, replace
the square weight by other powers and check the cutoffs.

### Study 484. Preserve partial boundaries

[Power weights](../tools/v9/evaluation/independent/DIMENSION.md#study-484-change-the-third-moment)
gave ten exact cutoffs and six lower bounds. Three full searches
returned nothing at the size limit before partial replay was added.
Next, prove or refute the unlimited range for widths one and two.

### Study 485. Resolve by a single squared norm

[A written proof](../tools/v9/evaluation/independent/DIMENSION.md#study-485-an-unlimited-range-for-the-zero-probe)
covers every length at widths 1 and 2 for exponent 1 and all
exponents at least 3. Seven L0 arguments passed. The first
fractional certificate failed. Next, test an exact decoder that
uses these bounds without enumerating all possible vectors.

### Study 486. Decode the zero reading

[The decoder](../tools/v9/evaluation/independent/DIMENSION.md#study-486-decode-a-reading-without-searching-the-box)
passed 118,471 source checks and rejected 174 mutations. One
source had a million entries. The decoder requires a valid reading.
Next, review related work and package the proof checks together.

### Study 487. Replay and check sources

[Clean replay](../tools/v9/evaluation/independent/DIMENSION.md#study-487-independent-replay-and-wider-source-review)
passed without building discovery. Direct sums gave the same
118,471-case digest. The source review found related work in
metric dimension and power sums. Priority is open. Next, inspect
the failures at width three for a rule across exponents.

### Study 488. The width-three case for odd powers

[Two corner probes](../tools/v9/evaluation/independent/DIMENSION.md#study-488-a-wider-range-for-odd-powers)
are the only possible individual probes at width ≥2. A written
proof settles all odd powers using the residue modulo six. Four
L0 arguments passed. Next, implement the wider decoder and
look for the remaining obstruction at even exponents.

### Study 489. Width-three decoder

[The wider decoder](../tools/v9/evaluation/independent/DIMENSION.md#study-489-decode-width-three)
matched all 262,228 tests. All 387 damaged answers failed.
Next, search for collisions at even exponents using differences
between the two unknown vectors.

### Study 490. Equal sixth-power readings

[Two different triples](../tools/v9/evaluation/independent/DIMENSION.md#study-490-a-collision-at-exponent-six)
tie at length 17. Every probe class had a checked collision.
The first search skipped a possible common suffix. Rerunning
without that restriction retained the example. Next, check length 16.

### Study 491. Certify the remaining gap

[Independent exclusion](../tools/v9/evaluation/independent/DIMENSION.md#study-491-prove-a-finite-exclusion-independently)
at length 16 examined 8,955,164 nodes. This settles exponent six
using the written reduction. Exponent eight is open above 19.
Next, use the failed budget to improve the search.

### Study 492. Recover a collision at length 22

[Mass bounds](../tools/v9/evaluation/independent/DIMENSION.md#study-492-restrict-the-total-change-in-mass)
cut length 20 from a limit of 50 million visits to 2,475,352.
A verified eighth-power collision occurred at length 22. Next,
exclude the remaining gap at shorter lengths.

### Study 493. Close the eighth-power cutoff

[Projection bounds](../tools/v9/evaluation/independent/DIMENSION.md#study-493-the-eighth-power-cutoff)
excluded a gap of two through length 21. The written reduction
and collision close this case. Next, review the evidence against
the V9 goals and look for gaps in the proof workflow.

### Study 494. Reverse generation from distance proofs

[Three proofs and six disproofs](../tools/v9/evaluation/independent/DIMENSION.md#study-494-store-both-sides-of-a-probe-claim)
passed after restart. Direct search left two neighbors open.
The common engine could not prove the length 16 positive case.
Next, verify a finite reduction to the last possible gap.

### Study 495. Replay the complete finite reduction

[The new reader](../tools/v9/evaluation/independent/DIMENSION.md#study-495-verify-the-reduction-for-each-finite-input)
proved 11 and disproved six. The length 15 binary goal remained
unknown. Next, add prefix coverage to the same evidence type.

### Study 496. One reader for all the finite cases

[Common replay](../tools/v9/evaluation/independent/DIMENSION.md#study-496-carry-a-binary-cover-in-the-journal)
gave 11 proofs and seven disproofs. All 230 mutations failed.
Next, let the journal select the next length from earlier bounds.

### Study 497. Query widths in sequence

[Sharing bounds](../tools/v9/evaluation/independent/DIMENSION.md#study-497-choose-the-next-length-from-the-journal)
reduced questions from 67 to 49 in decreasing order. Simultaneous
requests saved none. Next, replay every implied decision separately.

### Study 498. Replay 160 separate certificates

[All 111 transfers](../tools/v9/evaluation/independent/DIMENSION.md#study-498-check-each-answer-without-its-parent)
passed. Together with 49 direct answers this gave 78 proved and
82 disproved. Next, select the width from the open questions.

### Study 499. Choose both width and length

[Adaptive selection](../tools/v9/evaluation/independent/DIMENSION.md#study-499-let-the-engine-choose-both-coordinates)
used 41 questions in 11 rounds. All 119 transferred certificates
passed. Next, test how reading errors affect the projection argument.

### Study 500. Bound the error in two planar readings

[Two polynomial bounds](../tools/v9/evaluation/independent/DIMENSION.md#study-500-error-in-two-squared-distances)
passed L0 replay. The interior bound loses information at the
edge. The second one remains useful there. Eight changes failed.
Next, recover coefficients and proof terms by exact search.

### Study 501. Recover the first valid coefficient

[Product search](../tools/v9/evaluation/independent/DIMENSION.md#study-501-the-first-proof-can-give-a-weak-bound)
found 4 in both cases. The hand proof gives 16 in the interior.
Next, look for a matching upper bound from a feasible point.

### Study 502. Prove the best coefficient

[Equality witnesses](../tools/v9/evaluation/independent/DIMENSION.md#study-502-require-equality-at-a-feasible-point)
gave 16 and 4. Both inequalities and both sharpness checks passed.
Next, use the points before search to avoid testing product pairs.

### Study 503. Divide the residual after estimating the coefficient

[Median CPU time](../tools/v9/evaluation/independent/DIMENSION.md#study-503-use-equality-before-searching-for-proof-terms)
fell from 112.657 to 25.490 ms inside the half-plane. It rose
from 5.228 to 7.100 ms on the edge. Next, test transfer to
bounds whose proof needs a sum of products.

### Study 504. Learn squares from tight points

[Affine squares](../tools/v9/evaluation/independent/DIMENSION.md#study-504-transfer-the-equality-search-to-sums-of-products)
raised coverage from 4 to 10 of 19 public inputs. All complete
graphs remained unknown. Next, combine pairs of affine forms.

### Study 505. Combine learned forms

[Pair differences](../tools/v9/evaluation/independent/DIMENSION.md#study-505-take-differences-before-squaring)
raised coverage from 10 to 17. Cycles of lengths five and seven
have no nonzero affine form vanishing at every tight point.
Next, try a square with a different weight for each coordinate.

### Study 506. Use the derivative for a local square

[Weighted squares](../tools/v9/evaluation/independent/DIMENSION.md#study-506-use-a-different-square-at-each-vertex)
settled the two missing cycles. The combined count is 19/19 public
inputs with one repeated triangle. Related graph certificates are
known. Next, change the scales of the variables separately.

### Study 507. Change points and proofs separately

[Scaled proof search](../tools/v9/evaluation/independent/DIMENSION.md#study-507-separate-the-scales-of-points-and-proofs)
gave 164/164 against 47/164. Point scaling made no difference.
Next, remove the accidental equality points by using powers of two.

### Study 508. Remove accidental equality points

[Five controls](../tools/v9/evaluation/independent/DIMENSION.md#study-508-force-the-equality-search-to-change-coordinates)
needed both scaling changes. The other three runs solved zero.
Next, keep the ordinary multiplier fixed and change the local forms.

### Study 509. Search local signs with the ordinary sum

[Independent signs](../tools/v9/evaluation/independent/DIMENSION.md#study-509-change-the-signs-of-local-forms)
gave 124 proofs against 110 for paired signs. Next, check whether
an exhaustive search explains the difference.

### Study 510. Count all signs

[Exact enumeration](../tools/v9/evaluation/independent/DIMENSION.md#study-510-exhaust-both-sign-classes)
matched all decisions. Fourteen extra successes reduce to two
patterns. Next, vary the larger scale over a continuous interval.

### Study 511. Classify all positive scale ratios

[Two sign classes](../tools/v9/evaluation/independent/DIMENSION.md#study-511-a-continuous-boundary-for-two-sign-classes)
separate above ratio two for exactly two of the 26 cyclic patterns.
Next, allow several squares per variable with rational weights.

### Study 512. Mix the local squares

[One of eight failures](../tools/v9/evaluation/independent/DIMENSION.md#study-512-use-several-squares-in-one-row)
gave a 122-step proof with three squares at one vertex. Next,
extend that row along the path of an arbitrary odd cycle.

### Study 513. The sharp sign mixture limit

[The cut criterion](../tools/v9/SIGN_MIX.md) gives t ≤ 2(n−4) on
odd cycles. The ordinary one-row limit is 2. Nine finite proofs
and upper bounds passed. All 27 changes failed. The general argument
is written. Next, find optimal cuts and matching upper bounds
automatically on graphs other than cycles.

### Study 514. Find a matching obstruction by linear programming

[Cut packing](../tools/v9/SIGN_MIX.md#study-514-find-both-sides-of-the-limit)
gave 18 exact limits with 54 changes rejected. Both even-cycle
tests stayed open. Next, certify an unlimited multiplier.

### Study 515. Certify an unlimited weight

[Both even-cycle cases](../tools/v9/SIGN_MIX.md#study-515-check-an-unlimited-multiplier)
now pass. All 18 finite answers stayed unchanged. Next, compare
mixtures of signs with squares from unit vectors.

### Study 516. Use unit vectors

[Vector proofs](../tools/v9/SIGN_MIX.md#study-516-replace-sign-rows-by-unit-vectors)
beat signs in eight of nine cases. At length 21 the verified
weight is 234.840 against 34. Next, certify upper bounds by a
quadratic form on a path with opposite endpoints.

### Study 517. Certify vector upper bounds

[Exact matrix factors](../tools/v9/SIGN_MIX.md#study-517-bound-the-vector-limit-from-above)
gave nine upper bounds after a scale correction. The widest gap
is 0.288. Next, refine the rational construction.

### Study 518. Reduce the gap on all nine lengths

[Refined directions](../tools/v9/SIGN_MIX.md#study-518-refine-the-lower-certificate)
reduced the widest gap from 0.288 to 0.001. At length 21 the
interval is [234.922, 234.923]. Next, audit the new families
and methods without counting rescaled copies.

### Study 519. Audit families and operations

Clean verification gave [30 candidate families](../tools/v9/FAMILIES.md#study-519-include-symbolic-bounds-from-the-transfer-test)
and [34 proof methods](../tools/v9/TEMPLATES.md#study-519-audit-three-more-proof-operations).
Broad grouping gives 20 and 31. Next, remove the unit diagonal
condition for the seven-cycle.

### Study 520. Remove the diagonal restriction

[The seven-cycle](../tools/v9/SEVEN.md) admits the full cubic
certificate exactly up to 8 + 4√3. L0 checked the construction
and the scalar implication. All 19 changes failed. The reduction
is still written. Next, check coefficient extraction independently.

### Study 521. Bind the upper bound to the graph

[The independent reader](../tools/v9/SEVEN.md#study-521-verify-the-coefficient-reduction)
checked four coefficients and two Gram determinants. It rejected
13 modified reductions. The scalar proofs rejected 20 premise
changes. Next, search for a weight bound on longer odd paths.

### Study 522. Compare full and unit vector limits

[The ratio tends to one](../tools/v9/SEVEN.md#study-522-an-asymptotic-limit-on-longer-cycles)
by a written spectral estimate. Checked 462 finite constraints.
The 21-vertex case exceeds the reader cap. Next, seek strict
improvements over unit vectors beyond the seven-cycle.

### Study 523. Use equal arc length on an ellipse

[Eight constructions](../tools/v9/SEVEN.md#study-523-unequal-vector-lengths-help-on-longer-cycles)
beat the unit vector upper bounds. The equal-angle control failed
in all eight cases. Next, reduce the full matrix problem to a path
in a plane and estimate its optimal length.

### Study 524. Reduce arbitrary Gram dimensions to two

[The planar criterion](../tools/v9/PLANAR.md) is necessary and
sufficient. Seven L0 steps with 17 negative controls support
the written argument. Next, estimate the loss in radius at each
angle and test a path that follows it.

### Study 525. Determine the next term of the radius

[The radial profile](../tools/v9/PLANAR.md#study-525-the-next-term-of-the-optimal-radius)
improved all eight finite certificates. The length 21 weight rose
from 248.559 to 256.785. A written bound gives a radius increase
of (8−4√2)/π up to O(1/L). Next, find exact finite upper bounds
without assuming the path follows a smooth curve.

### Study 526. Fit a full matrix and verify both bounds

[Eight intervals](../tools/v9/PLANAR.md#study-526-certify-both-endpoints-on-finite-paths)
have width below 0.0001. All 48 changes failed. The nine-cycle
interval suggests 18 + 8√2. Next, check the exact value.

### Study 527. Recover the exact nine-cycle limit

[The path reader](../tools/v9/PLANAR.md#study-527-exact-recovery-on-the-nine-cycle)
proved feasibility at 18+8√2. A 27-step implication supports
the written upper proof. Ten path and eight premise changes failed.
No larger cycle gave a fit. Next, infer which steps lie on a line
and use that information to sharpen the search.

### Study 528. Learn where the path turns

[Four proofs](../tools/v9/PLANAR.md#study-528-learn-where-the-path-turns)
selected period two. A sign error caused ten failures. After correction
all ten intervals had width below 0.0000001. The original solver missed
this target on all six transfer sizes. Next, certify roots and optimality
without rounding the path.

### Study 529. Certify the optimal path pattern on ten sizes

[Exact contraction checks](../tools/v9/PLANAR.md#study-529-verify-the-proposed-turns-at-the-optimum)
isolated ten roots. The initial box at seven was too wide for the
comparison. Its image resolved the issue. All 55 changes failed.
The optimality implication is written. Next, check for published
results on the weighted odd cycle and identify the scope of the result.

### Study 530. Compare the weighted cycle with earlier results

[The review](../tools/v9/PLANAR.md#study-530-compare-the-question-with-earlier-work)
matched the five-cycle to a published result. It found related
higher-level results. Priority for longer cycles remains open.
Next, move the weighted vertex off the cycle. Test whether the
vector coloring bound then controls the unrestricted limit.

### Study 531. Put the weighted vertex outside the graph

[Vector coloring](../tools/v9/ISOLATED.md) gives a written formula
for the unrestricted limit. Uniform edge weights gave six tight
pairs, two wide pairs and two misses on finite cases. All 48
mutations failed. Next, learn edge weights for the four failures.

### Study 532. Fit the edge weights

[Weighted search](../tools/v9/ISOLATED.md#study-532-fit-the-edge-weights)
closed the four gaps. Ten finite pairs passed, as did rejection of
60 mutations. The joined rings used only the pentagon for the upper
bound. Next, use sparse proofs to generate other graphs.

### Study 533. Reuse a sparse upper proof in reverse

[Graph generation](../tools/v9/ISOLATED.md#study-533-generate-graphs-from-a-sparse-upper-proof)
first missed all 43 edge additions. Folding onto the active
vertices allowed 13. All 16 selected graphs passed. Five damaged
upper proofs failed. Do not count these variants as new laws.
Next, test reuse on symbolic problems outside graph bounds.

### Study 534. Search for equations between measurements

[Polynomial elimination](../tools/v9/IMPLICIT.md) found 17 identities
on ten public sources. Reuse cut row reductions from 649 to 432.
All 34 damaged inputs failed. Two sources share equations up to
order. Next, detect the exchange and replay the transferred laws.

### Study 535. Locate shared equations

[Transport](../tools/v9/IMPLICIT.md#study-535-match-reordered-observations)
found three directed matches in 44 comparisons. It also transferred
15 minor equations and five distance equations. All 56 checks
passed. The five-point distance search found ten cubic equations.
Next, try a change of coordinates and measure the remaining gap.

### Study 536. Use midpoints in the four-point law

[Linear substitutions](../tools/v9/IMPLICIT.md#study-536-generate-equations-with-midpoints)
gave ranks 1, 10, 50 and 175. The first check included an absent
seven-label block. Corrected the support bookkeeping. Next, check
the ranks independently and prove the result for arbitrary size.

### Study 537. Pass from local identities to all planar sizes

[The dimension proof](../tools/v9/IMPLICIT.md#study-537-a-basis-for-every-number-of-planar-points)
uses six finite rank calculations. Eleven local identities passed
22 L0 checks. All 25 mutations failed. The argument for arbitrary
size is written. The Gram matrix method is known. Priority for the
midpoint choice remains open. Next, audit overlap with other sources.

### Study 538. Audit the observation maps

[Clean family replay](../tools/v9/FAMILIES.md#study-538-group-equations-by-the-measured-quantities)
gave 38 candidate groups. The broader review gives 23. Matrix traces
repeat scalar power sums. The two length identities share a norm.
The count is below 50. Next, search for conservation laws and use
each verified law to generate other systems.

### Study 539. Reverse the conservation equations

[Eleven systems](../tools/v9/CONSERVE.md) gave 26 retained quantities
through degree five. The damped oscillator gave none. Adding the
product constraint removed all six alternative quadratic directions
on a periodic lattice. Cubics recovered one alternative. Next, test
whether a local formula gives a symmetry at every period.

### Study 540. Find a rule valid for every period

[Local search](../tools/v9/CONSERVE.md#study-540-remove-the-fixed-period)
recovered three known symmetries. Only a corrected representative
of the finite cubic gives the displayed local rule. All pairs
commute. Retaining only first-order terms fixed a replay failure.
Next, infer a map from local conservation laws to symmetries.

### Study 541. Restore the series dependencies

The [registry](../tools/v9/formulas/registry.py) restores all 1,359
numerical matches from study 15.2. Exact elimination linked 32
duplicates and 1,172 combinations to 155 retained rows. The initial
duplicate check missed that a retained row represents itself.
After correction the independent reader verified 1,204 links and
rejected 1,204 changes. The only unresolved inputs are row 138
and its duplicate match 736. The 1,357 proved records include
derived statements. Do not add them to the distinct formula count.
Next, integrate a checked binomial sum a second time.

### Study 542. Integrate an odd shift twice

[The second primitive](../tools/v9/formulas/README.md) used all
138 positive odd-shift parents. The reader checked the two
derivatives and both endpoint coefficients. All 690 changes failed.
The series intervals agreed to the stated tail bounds. The analytic
bridge is written. These are instances of one law. Next, vary the
coefficient of n and quotient equivalent denominators.

### Study 543. Identify proportional denominators before search

[The general law](../tools/v9/formulas/README.md#studies-542543-integrate-the-verified-series-again)
covers arbitrary positive m,d with integral (j−1)d/m. In the
bounded test 973 of 2,160 triples met all conditions. Reduction
left 429 representatives and saved 544 searches. The independent
reader checked all 973 and rejected 1,951 changes. The general
argument is written. Next, test incoming formulas before admission.
