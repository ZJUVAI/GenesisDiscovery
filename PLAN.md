# GenesisDiscovery Plan: A Discovery Engine for Equations and Inequalities

Current implementation (2026-11-03): constants refactor complete for numeric experiments.
See the final progress entry for the new storage, run and check interfaces.
The experiment records below describe earlier work; their candidate files were not imported.

Status (2026-11-01): plan agreed. **M0, M1 done. M2/M3/M4 partly done: PSLQ, PCF search with a fast MITM filter, known-formula index from Cohen's dictionary, contraction normal form. Not done: certificate replay, full literature check of the unverified log 3 / sqrt(2) log(1+sqrt(2)) fractions, CMF search beyond degree 4.**
The previous plan, code, reports and experiment record are on the local branch `legacy-2026-11`
(commit `b7f3128`). Read them with `git show legacy-2026-11:PLAN_legacy.md`.

## 1. Goal

Build a commercial-grade research tool that finds **new** mathematical relations:

1. **Version 1: constant equations.** Integer relations among constants and formulas for constants:
   polynomial continued fractions (PCFs), series, integrals. For example, new formulas for ζ(3),
   Catalan's constant G, ζ(5), π.
2. **Version 2: algebraic identities** in free variables.
3. **Version 3: inequalities** (Schur, Nesbitt type, and new ones).

All three use **one shared core**. A domain adds only its generators and its proof rules.

"Commercial-grade" means: a package installable with `uv`, typed, tested, documented,
reproducible, with a stable CLI and stable file formats. It does not mean a hosted service.

## 2. Lessons that shape this plan

### 2.1 From our own work (see `PLAN_legacy.md`, `RESULTS.md` on branch `legacy-2026-11`)

- Seven rounds of constant search (linear, quadratic, Apéry neighbourhood, factorial ratio, weighted,
  multinomial, odd binomial) found **no new formula**. Every hit was a known formula in another form
  (index shift, Möbius transform, termwise scaling, telescoping difference).
- Removing proven dependencies **before** PSLQ cut successful-but-useless tasks from 149 to 3 and
  runtime by 5x. Equivalence detection is the most important part of the engine, not the search.
- What worked and must be kept (re-implemented, not copied): the allowlist parser, two-precision
  PSLQ check (200 and 400 digits), telescoping certificates (Gosper + exact replay), exact term
  identity checks, dependency elimination, resumable SQLite runs, separate evidence levels.
- What failed: two overlapping engines (`rde/*.py` and `rde/constant_discovery/`), 13 one-off scripts,
  results with no single index, Python 3.8 limits.

### 2.2 From the Ramanujan Machine papers (`papers/`)

| Idea | Paper | Use in our engine |
| --- | --- | --- |
| Meet-in-the-Middle over PCF coefficients | Nature 2021 (1907.00205) | Fast first filter: hash low-precision values, match against a constant table. |
| Convergence dynamics ("Blind-Delta") | NeurIPS 2024 (2412.16818) | Fingerprint each PCF by its convergence rate and irrationality measure δ, not by its value. Cluster without a target constant. |
| Berlekamp–Massey on integer sequences (ESMA) | ICML 2023 (2212.09470) | Second generator: find recurrences directly from sequences of constants. |
| Irrationality measure from a PCF | Arnold Math J 2024 (2111.04468) | Rank candidates by δ. δ > 0 is the interesting signal (Apéry-type). |
| Conservative Matrix Field (CMF) | 2303.09318, PNAS 2024 (2308.11829), 2507.08138 | Record field membership and exact transformations. A known field can generate unpublished explicit formulas under the user decision of 2026-11-03. |
| Euler PCF ↔ series conversion | 2308.02567 | Proof rule: reduce Euler-type PCFs to a sum, then prove the sum. |
| Hypergraph of constants (Ramanujan Library) | ICLR 2025 (2412.12361) | Knowledge store: constants are nodes, proven relations are edges. PSLQ over small subsets of nodes. |
| Formula harvesting and unification | NeurIPS 2025 (2502.17533) | Literature check: compare new results with a database of known formulas, by symbolic equivalence. |

## 3. Evidence levels (used everywhere)

Each relation has one level. Each relation also has a `digits` field. The `digits` field
records the precision reached. Do not merge levels in a report.

Naming rule: each level name is one past-participle word. The word names the check done on
the relation. The table below lists the levels in order of strength. A weak hit is not a
separate level. Write it as `numeric` with a low `digits` value.

| Level | Meaning | Requirement |
| --- | --- | --- |
| `numeric` | The relation holds by numerical check. `digits` gives the strength. | `digits` = decimal digits the fixed coefficients cancel to, on a fresh evaluation. Only `digits >= 400` is strong evidence. Check this at both 200 and 400 digits. Below 400 digits, do not report the relation as a result. |
| `known` | The relation is a known formula. | An exact equivalence certificate links it to an entry in the known-formula store (`data/known/`). |
| `proved` | The relation is a theorem. | An exact certificate (sympy / Fraction) proves it, and the proof replays. |
| `checked` | A novelty review is done. | The store, LIReC, OEIS, DLMF, and the literature were searched. The record states where. This level says a search ran. It does not say the relation is true. |

Use the word "new" only for a `checked` result with no match. The relation must also be
`proved`, or `numeric` with `digits >= 400`. In every other case, call the relation
"unverified".

## 4. Architecture

Package name: `genesis` (source in `src/genesis/`). Python 3.12, managed by `uv`.

```
src/genesis/
  core/
    expr/         safe AST, parser (no eval), canonical form, hashing, printing (LaTeX, text)
    numeric/      mpmath evaluation with tracked precision; error estimates; interval checks
    relation/     integer-relation finders behind one interface: PSLQ, LLL, MITM hash match,
                  exact kernel (Fraction) for algebraic grids
    verify/       recheck at higher precision; certificate types and replay
    equivalence/  canonical classes: Möbius / termwise scaling of PCFs, index shifts,
                  CMF membership, dependency elimination
    store/        SQLite store: runs, expressions, values, relations, certificates, sources
    knowledge/    known-formula store and the constants hypergraph
    run/          config (pydantic), task scheduler, worker pool (<= 48 procs), resume
    report/       Markdown / HTML / JSON reports from the store
  domains/
    constants/    v1: PCF families, series templates, ESMA, Blind-Delta metrics, CMF tools
    algebraic/    v2: identities on rational grids, exact kernels
    inequality/   v3: LP / SOS search, proofs
  cli.py          `genesis run | verify | report | known | doctor`
tests/            unit, property (hypothesis), benchmark (known formulas), regression
configs/          one YAML per experiment family
docs/             user guide, architecture, file formats, evidence levels
data/known/       curated known-formula files (tracked, small)
results/          run outputs (git-ignored)
papers/           source papers (git-ignored, kept)
```

### 4.1 The shared core interface

A **domain** provides only:

1. `generate(config) -> Iterable[Expr]` (candidates).
2. `features(expr, precision) -> vector` (values, or values at grid points).
3. `prove(relation) -> Certificate | None` (domain proof rules).
4. `equivalence_key(expr)` (domain canonical form).

The core does the rest: evaluation, relation search, two-precision check, dedup, equivalence,
storage, scheduling, reports. A relation found by constants or by algebra looks the same in the store.

### 4.2 Pipeline for one run

```
generate -> canonicalize -> drop known classes -> evaluate (low prec)
  -> fingerprint (value, δ, convergence rate) -> relation search (MITM, then PSLQ)
  -> recheck at 2 precisions -> equivalence vs knowledge store -> try proof
  -> store with evidence level -> report
```

## 5. Engineering standards

- `uv` project: `pyproject.toml`, `uv.lock`, `.python-version` = 3.12. `uv sync` and `uv run` only.
- Lint and format: `ruff`. Types: `mypy --strict` on `core/`, normal on domains.
- Tests: `pytest`, `hypothesis` for parser and canonical form, benchmark suite of known formulas
  (must be found again), negative controls (random constants must give no relation).
- Coverage target: 90% on `core/`.
- `pre-commit` hooks for ruff, mypy, and fast tests.
- Every run writes a manifest: config hash, git commit, package versions, seed, precision, time.
- No `eval`/`exec`. Exact arithmetic for all accept decisions. Float64 for search only.
- Docs in `docs/`. Public API has docstrings. Progress is recorded in this plan.
  Use semantic versions.
- `AGENTS.md` updated for the new layout and Python 3.12.

## 6. Milestones

Each milestone ends with: tests pass, `ruff` and `mypy` clean, short note in this file.

| # | Milestone | Done when |
| --- | --- | --- |
| M0 | **Save and clean.** Save a snapshot of all current files (see §7). Delete the old code. Set up the `uv` project skeleton, tooling, empty package. | `uv run pytest` passes on the empty skeleton. Old work is recoverable from the snapshot. |
| M1 | **Core: expr + numeric + store.** Parser, canonical form, evaluation with precision tracking, SQLite store, run manifest. | Property tests for parse/print round trip. Known constants evaluate to 1000 digits. |
| M2 | **Core: relation + verify.** PSLQ, LLL, MITM, two-precision check, certificate replay framework. | Recovers 12 benchmark relations (log 2, π², Li₂(1/2), Apéry ζ(3), Catalan series). Zero hits on 100 random negative controls. |
| M3 | **Constants domain: PCFs.** PCF evaluation, convergence rate, δ fingerprint, MITM search over coefficient boxes, worker pool. | Recovers the known PCFs for e, π, log 2, ζ(3) (Apéry), G from the Nature paper. |
| M4 | **Equivalence + knowledge.** Möbius / scaling classes, index shifts, CMF membership test, known-formula store, dependency elimination. | All 7 legacy rounds' hits are classed `known` automatically. |
| M5 | **Discovery run v1.** Target ζ(3), ζ(5), G, and constants from the Ramanujan Library. Rank by δ. Literature check of the top results. | A report with every relation at its evidence level. Any "new" claim has a literature record. |
| M6 | **Algebraic domain (v2)** on the same core: identities first, then inequalities (v3). | Rediscovers Schur and Nesbitt through the shared core. |

## 7. Decisions (2026-11-01)

- Commercial-grade quality means a research tool built to product standards, not a hosted service.
- Constants first. All domains share one core from the start.
- Python 3.12 via `uv`.
- Rewrite. The old code is deleted from `main`. All old files (including untracked code, the old
  plan, reports, `RESULTS.md`) were saved first on the local branch `legacy-2026-11`.
- `results/` (107 MB, including the LLM adapter and archived literature source pages) was deleted.
  It was never in git. Source pages are fetched again when needed.
- Knowledge sources: the curated offline store in `data/known/` first; LIReC, OEIS, DLMF and
  Wikipedia when a literature check needs them. Record the URL and access date of each source.
- No git remote. CI is local: `uv run pre-commit run --all-files`.
- Search budget: at most 32 CPU-hours per discovery run (with at most 48 workers).

## 8. Progress record

### M0 (2026-11-01): done

- Snapshot commit `b7f3128` on branch `legacy-2026-11` (52 files). Not pushed.
- Deleted from `main`: `rde/`, `scripts/`, `configs/`, `tests/`, `results/`, caches.
- New skeleton: `pyproject.toml` (hatchling, Python 3.12, ruff, mypy strict on core, pytest,
  hypothesis, pre-commit), `.python-version`, `uv.lock`, `src/genesis/` with `core/`, `domains/`,
  `cli.py` (`genesis doctor`, `genesis --version`), `tests/test_cli.py`.
- Checks: `uv sync` OK (Python 3.12.13). ruff format and check clean. mypy clean. pytest 3 passed.
- `AGENTS.md` and `README.md` rewritten for the new layout. `.gitignore` now tracks `PLAN.md`.

### M1 (2026-11-01): done

- `core/expr.py`: allowlist parser (no `eval`), canonical form, printing. Property tests (hypothesis):
  parse/print round trip and idempotent canonical form. Bad input and deep nesting are rejected.
- `core/numeric.py`: mpmath evaluation with guard digits. pi, zeta(3), Catalan checked to 1000 digits.
- `core/store.py`: SQLite store, run manifests (config, git commit, versions, seed), one level per relation.

### M2 / M3 (2026-11-01): partly done

- `core/relation.py`: PSLQ wrapper (tolerance 10^-(0.8 dps)), two-precision check (200, 400 digits).
  Negative control: 30 random vectors, zero hits. Not done: LLL, MITM hash, the 12-relation benchmark.
- `domains/constants/pcf.py`, `search.py`: exact convergents, convergence test, delta estimate,
  normal form (shift, sign, content), worker pool with a CPU-hour limit, progress log.
  Search = Moebius relation `[x*c, x, c, 1]` for each target constant `c`.
- Lesson: the first (4,2)-degree run had no progress log and used about 24 CPU-hours before I stopped it
  (by PID). Now: leading-root test prunes slow fractions, progress is printed, and a wall limit
  `budget_cpu_hours / workers` stops the run.
- Not done: M4 equivalence and knowledge store. Hits stay `numeric` and "unverified".

### First discovery runs (2026-11-01)

- Box (2,1), |coeff| <= 4, 8 targets: 22 numeric hits, all low-degree or known classes (pi, log 2, sqrt 2).
- Box (4,2), |a| <= 3, |b| <= 3, 8 targets, 40 workers, about 22 min wall (about 15 CPU-hours): 14 raw hits,
  7 hold at 200 and 400 digits (level `numeric`). They are pi / zeta(2) forms with a common factor
  (reducible, classic Brouncker type) and one Catalan fraction:
  `1/G = 2 - 4/(7 - 32/(19 - 162/(37 - ...)))` (a = -2n^4, b = 3n^2+3n+1), checked independently to 60 digits.
- Literature check (web search, 2026-11-01): the Catalan fraction is listed in arXiv 2607.06581.
  Result: `known` by source, not new. Recorded in `data/known/pcf.json`.
- Box (6,3), |a| <= 1, |b| <= 3, targets zeta(3), zeta(5), Catalan, pi^3, log 2, pi (1458 tasks, ~12 min wall):
  one hit, a reducible pi form (same class as the (4,2) pi hits). Nothing for zeta(3), zeta(5).
  Apery's zeta(3) fraction (b = 34n^3+...) lies outside such small boxes: coefficient boxes are too
  small for new Apery-type fractions. Next step needs CMF-guided generation, not larger boxes.
- Structured Apery-family search (`apery_family.py`: a = -c n^6, b = (2n+1)(alpha n^2 + alpha n + beta),
  c <= 100, alpha <= 60, |beta| <= 100; 6 targets; 40 workers). It recovers Apery's zeta(3) fraction
  (b = 34n^3+51n^2+27n+5). All 15 hits are scalings (c = k^2) of two fractions: Apery's and
  b = (2n+1)(3n^2+3n+1). The second is NOT a contraction of Apery's (its convergents differ).
  Literature check: found in Cohen's dictionary (arXiv 2607.06581, text checked in the PDF) as
  `zeta(3), (2n-1)(3n^2-3n+1), a = -n^6, start 8/7`. Level: `known`. Not new.
- Known-formula index (`known.py`): parses the 1209 machine-readable entries of Cohen's dictionary
  (`data/known/cohen_dictionary.txt`) into 2467 normalized (a, b) classes. It matches Apery's zeta(3),
  the (3n^2+3n+1) zeta(3) fraction, and the Catalan fraction automatically (test added).
  Dictionary convention: list form `[b0,B],[a0,A]` means x = b0 + a0/(B(1) + A(1)/(B(2)+...)).
- General quadratic-b family (a = -c n^4, b general quadratic): first run used ~31 CPU-hours with no
  streaming and was stopped by PID (results lost). Rerun with streaming and an 8 CPU-hour limit
  covered only 2 of 40 tasks and gave no hits. This family is too costly at the current speed;
  next: a faster first filter (float or numpy recurrences, meet-in-the-middle) before big boxes.
- Fast search (`fast_family.py`): numpy float64 continued fractions for a whole grid of b at once,
  then lookup in a sorted table of Moebius images (alpha t+beta)/(gamma t+delta), |coeff| <= 12,
  of 7-10 targets (meet-in-the-middle). Tolerance 1e-12. Float only finds candidates; each one is
  confirmed with exact integers and PSLQ (30+ digits; most to 60-300 digits). About 1000x faster.
  Runs (4 minutes each, streamed): (a) a = +-c n^4, b quadratic, c <= 200, lead <= 100, |low| <= 100:
  only the known Catalan fraction. (b) a = +-c n^6, b cubic, c <= 150, lead <= 60, |low| <= 20:
  only the known zeta(3) fraction. (c) a = +-c * prod(n+u_i), u_i in {-1,0,1,2}, b quadratic,
  c <= 50: 22 confirmed. After contraction normal form (a, b) -> (a/(l(n)l(n-1)), b/l(n)), 13 match
  the dictionary index; 9 do not. The 9 are low-degree pi, log 2 and Catalan fractions with shifted
  b (for example a = -2n^2, b = 3n+3 for log 2). They look like Bauer-Muir variants of known
  parametric families but I did not prove that. Level: `numeric`, **unverified** (no literature match).
- Index fix: free parameters (u, v, w, a0..., not only k) now take integer values -3..5 and
  fractional coefficients are scaled to integers: 12625 known classes. With it, the unmatched
  count fell from 9 to 5. The 5 are saved in `data/candidates/unverified_pcf.json`. All hold at
  200 and 400 digits (level `numeric`). Literature check so far: only the dictionary index.
  One web search for the log 2 one (a = -9n^2, b = 10n-3) found the neighbouring listed family
  (a = -9n^2, b = 10n-5, k = 2) but not b = 10n-3. They may still be Bauer-Muir variants.
  To settle: derive each from a listed fraction by Bauer-Muir (Cohen sec. 5) or read the dictionary
  sections on log 2, Catalan, pi by hand. Until then they are **unverified**, never "new".
- Bauer-Muir test for the log 2 candidate (a = -9n^2, b = 10n-3) against the listed fraction
  (a = -9n^2, b = 10n-5): I solved for the transform sequence r(n) from the exact convergents
  (offsets -2..2). r(n) is not a simple rational function (for example -2452/97, -12641/427, ...).
  So it is not a plain Bauer-Muir child of that fraction. This does not rule out other links (a
  Moebius map of the start values, or another parent). Status unchanged: unverified.
- Convention fix in the index: dictionary entries (list and plain form) use b_o(n) = B(n+1),
  a_o(n) = A(n); negative k allowed. All 5 remaining candidates then match dictionary families
  (16034 classes): level `known`, saved in `data/candidates/known_pcf_matches.json`.
  The log 2 one is family 5.3.75 at k = -1, outside the stated range k >= 0 (an extension, checked
  numerically for b = 10n+c with c = 5 mod 8, c from -27 to 29).
- General quadratic numerator x linear denominator (`scan_quad_lin`): a(n) = al n^2 + be n + ga
  (|al| <= 40, |be|, |ga|, |b0| <= 30), b(n) = b1 n + b0 (b1 <= 40), 9 targets, 173 s on 40 workers
  (about 2 CPU-hours). 432 raw, 24 confirmed with exact PSLQ, all 24 match the dictionary index.
- New targets (log 3, pi*sqrt(3), pi*sqrt(2), sqrt(2)*log(1+sqrt(2)), log 2 * log 3, Li3(1/2), pi^2 log 2,
  pi*zeta(3), gamma, e*pi) with the quadlin, shifted-numerator and quadratic families: 891 raw,
  30 confirmed (PSLQ, 35-229 digits). 10 match the dictionary index. 20 do not, all for log 3 and
  sqrt(2)*log(1+sqrt(2)). They are artanh-type constants. The simplest, a = -n^2, b = 4n+2 for log 3,
  is Gauss's classical continued fraction for log((1+z)/(1-z)) at z = 1/2 (scaled by 2). The
  dictionary lists such families with a free rational z, which my integer-parameter index cannot
  reach. So these are expected to be classical or their Bauer-Muir variants. **Unverified**, not new.
  To settle: add rational-z families (Gauss, Euler) to the index.
- Added `gauss_artanh_classes` (Gauss's fraction for log((1+z)/(1-z)), z = p/q). It settles 2 of the
  20 log 3 / sqrt(2) log(1+sqrt(2)) fractions (a = -n^2, b = 4n+2 and a = -16 n^2, b = 10n+5).
  The other 18 are unverified; the shifted ones (b = 10n + c) look like the same kind of
  k-shifted family as the log 2 case (family 5.3.75), now for z = 4/5.
- M2 additions: exact LLL relation finder (`find_relation_lll`, Fractions, small dimension) and a
  benchmark test: 12 known relations recovered by both PSLQ and LLL,
  and 0 hits on 100 random vectors for each finder. Still missing for M2: MITM in `core/`
  (it lives in `domains/constants/fast_family.py`), certificate replay framework.
- Hand-read of the dictionary (log(3), sqrt(2) log(1+sqrt(2)) sections): the dictionary has
  log(1+sqrt(2))/sqrt(2) families `b = 6n-3+2k, a = -8n^2` (4773) and `b = 4n+4u-2, a = -2n(n+2u)`
  (4800), and Pi/sqrt(3) +- log(3) families (7480-7640), but no pure log(3) family. So the 12
  sqrt(2)*log(1+sqrt(2)) hits with a = -8n^2 are covered (k negative), while hits with a = -8n(n-1) or
  with a linear term, and the 16 log(3) hits other than Gauss, are NOT listed there. Status: unverified.
  They may still follow from a family with a free rational z that I did not search for.
- Family scan of the unmatched pure-quadratic hits (b = b1*n + c, c from -60 to 60, exact PSLQ):
  log 3 with a = -16 n^2, b = 10n + c: relation for c = 5 + 6k, k from -4 to 3 (step 6). The
  Gauss member is c = 5; the unmatched hits c = 11 and c = -1 are k = 1 and k = -1 of this chain.
  sqrt(2) log(1+sqrt(2)) with a = -8 n^2, b = 6n + c: c odd from -7 to 9 (step 2), the listed
  dictionary family 6n-3+2k extended to negative k. log 3 with a = -6 n^2, b = 5n + c: c = 3..7 only.
  So these hits are shift chains of a Gauss-type or dictionary family: the same pattern as log 2.
  Numeric evidence, not a proof, and no source states the chain for log 3. Status: unverified.
- CMF generator (`cmf.py`, from arXiv 2303.09318 Sec. 4.1): conjugate pairs (f, fbar) of polynomials
  (linear + quadratic condition), solved by an exact nullspace and bounded integer combinations, with
  fbar(x,y) = f(+-x, +-y). Checks (tests/test_cmf.py): the paper's zeta(3) pair is conjugate,
  MX MY = MY MX holds at sample points, its row y=0 is the Euler fraction b = -n^6,
  a = n^3 + (n+1)^3, and the diagonal path from (0,0) converges to 1/zeta(3) - 1.
  Enumeration: degree 3 with coefficients up to 3 gave 116268 + 160 + 2240 pairs, degree 4 with
  coefficients up to 1 gave 2460 (136688 in all). Rows y = m (m from -4 to 5) are almost all slowly
  convergent (1073 unique rows, nothing confirmed). Diagonal paths from (s,t) in {(0,0),(1,0),(0,1)}
  with the fast Moebius-table filter: 97 raw hits in 26 s on 40 workers, in 30 fields: log 2
  and pi (degree 1), pi^2 and log 2 (degree 2), and zeta(3) only for the paper's own field (+- sign).
  So the generator rediscovers the known zeta(3) field and no new field in this range. Driver scripts
  are not in the repo yet (they lived in the scratchpad); the library functions are.
- CMF extension: 36926 more pairs (degree 4 with coefficients <= 2 for fbar(x,y) = f(x,-y); degree 4,
  coefficients <= 3 for f(-x,-y); degree 5, coefficients <= 1 for all three symmetries). Diagonal
  evaluation (offsets (0,0),(1,0),(0,1)): 45 raw hits, all in degree-1 and degree-2 fields (log 2, pi,
  pi^2). No zeta(3), zeta(5) or Catalan field in these ranges. Nothing new.
- Homogeneous CMF fields (`symmetric_pairs(..., homogeneous=True)`, degrees 2 to 9, coefficients up to
  50, three symmetries): the nullspace has dimension <= 3, so large ranges are cheap. 24806 pairs, almost
  all in odd degree 3, 5, 7, 9 with fbar(x,y) = f(-x,y). Diagonal evaluation (15 targets incl. zeta(5),
  zeta(7), pi^4, pi^5): 97 raw hits. The 92 zeta(7) hits are false positives: f = al y^7 + be x^7, exact
  products agree only to about 12 digits (slow convergence), no PSLQ relation. The other 5 are the paper's
  zeta(3) field and a pi^2 field. So no zeta(5) or zeta(7) field in this family. Note: a float filter with
  1e-10 tolerance and 15 targets lets chance matches through; the exact check (30+ digits) removes them.
- Correction to the next entry: my first path run started at (0,0), where b(0) = 0 makes the first
  matrix singular, so every path returned nothing (a bug). Fixed (start at (1,1)). Rerun with exact
  PSLQ (coefficient bound 10^6, 8 targets, 6 directions, ~190000 pairs, 128 s): 216 hits, all in the
  paper's zeta(3) field (also scaled copies), pi^2 fields and log 2 fields, in every direction. The
  pipeline reproduces known fields correctly. No new constant (no zeta(5), Catalan, zeta(7)).
- Other path directions (first, buggy run): macro-steps of p right moves then q up moves, (p,q) in {(1,2),(2,1),(1,3),(3,1),
  (2,3),(3,2)}, from (0,0), on every pair of degree >= 2 found so far (about 190000), with the same
  Moebius-table filter (|coeff| <= 12, tolerance 1e-11): 0 hits in 56 s. The filter would miss relations
  with larger coefficients (limits from other paths differ from the diagonal one by a Moebius map
  with the matrix entries along the path), so this is weak evidence. Next: PSLQ with larger bounds
  on the fields whose paths converge fast.
- Unsymmetric homogeneous pairs (`homogeneous_pairs`, f and fbar independent, degrees 2 to 12,
  coefficients up to 10): the joint linear condition always has a 4-dimensional solution space;
  2822 pairs. Exact path PSLQ (5 directions, 10 targets incl. zeta(5), zeta(7), Catalan, log 3):
  30 hits, all the paper's zeta(3) field or pi^2 fields (scaled copies). Nothing new.
- Chain test of the 18 unmatched log 3 / sqrt(2) log(1+sqrt(2)) fractions (shift b -> b + c, c in
  -40..40, exact PSLQ; `data/candidates/log3_sqrt2_chain_check.json`): 2 are chain members of Gauss's
  log 3 fraction (step 6, Gauss member at shift -6 or +6): `known`. 11 lie in
  arithmetic chains (steps 2, 6, 7, 8) with no known member: one-parameter families, unlisted in the
  dictionary: `unverified`. 5 show no chain (the test needs 60 digits and these converge slowly, 35-40
  digits): `unverified`.
- Web search (standard mode, 2026-11-01) for the sqrt(2) log(1+sqrt(2)) fractions with a = -8n(n-1),
  b = 6n + c: no page states them; the only hit is the dictionary (arXiv 2607.06581), whose listed
  forms differ. One thin search and one index lookup are not a literature review. These fractions
  stay `unverified`; to reach `checked` someone must read the dictionary's section for
  log(1+sqrt(2))/sqrt(2) (lines 4682 to 4861 of data/known/cohen_dictionary.txt) and search OEIS and
  the Ramanujan Machine and LIReC databases.
- **Best candidate so far** (`data/candidates/sqrt2log_two_param_family.json`): the sqrt(2) log(1+sqrt(2))
  chain hits are one family K(-8n(n+u) / (6n+c)). For u = 0..4 and a run of odd c (starting near 4u-5)
  there is a Moebius relation with the constant; 8 members (u = 1..4) hold at 200 and 400 digits. I read the
  dictionary's log(1+sqrt(2))/sqrt(2) section (5.3.94 to 5.3.97): 5.3.94 has only u = 0 (a = -8n^2,
  b = 6n-3+2k); a free u is listed only for the 4n family (5.3.95). One web search found nothing. So the
  u-parameter generalization is not in the sources I checked. Level: `numeric`, a conjecture. Not proved
  (a proof could use Bauer-Muir in u). Not `checked`: LIReC, OEIS and the Ramanujan Machine
  database are not searched. Please do not call it new before that.
- Two more web searches for the u-family (extended and standard): no source states it. Related but not equal:
  arXiv 2601.11892 (two-parameter arctan(p/q) family), 2403.09729 and 2211.01058 (proofs of Ramanujan Machine
  conjectures). The Ramanujan Machine and LIReC databases cannot be queried through web search alone.
  The family therefore stays `numeric`: not found in the dictionary or by 3 web searches; no proof.
- Proof attempt for the u-family (c -> c+2 as a Bauer-Muir step): I solved for the transform sequence r(n) from
  exact convergents, for (u, c) in {(0,1), (0,3), (1,3), (2,5)}, assuming the same numerators, convergent offsets
  -2..2. No simple r(n) came out. This test is too narrow (a Bauer-Muir step changes the numerators too, and
  the start values differ by a Moebius map). It is a failed attempt, not a refutation. A proof still needs the
  general transform with unknown r(n) and the invariant a(n) a(n+1) / b(n+1) to compare fractions up to scaling.
- Second proof route for the u-family: check whether the denominators q_n are hypergeometric (then a
  closed form would follow). For (u, c) = (0,3) and (1,3) they are not (q_6 = 3^2 * 23 * 76697 and
  3^2 * 275039; ratios q_n/q_{n-1} have no low-degree rational form). So a proof needs a contiguity
  (Bauer-Muir or Zeilberger-type) argument, not a closed form.
- LIReC check: the package is not on PyPI. Its source (github.com/RamanujanMachine/LIReC, read only) shows a
  public read-only database login in `LIReC/db/access.py` (user `spectator_public`). I tried a direct read-only
  Postgres connection to that host and the permission system denied the action, so I stopped. The database is
  NOT queried. If you want it done, run the query yourself or allow that connection in the Bash permission rules.
- Structure of the u-family (data for u = 0 and u = 1, odd c from -5 to 15, exact PSLQ at 58 digits): write
  x(c) = -(N_L K + N_0) / (D_L K + D_0) with K = sqrt(2) log(1+sqrt(2)). In every case N_L = c * D_L
  exactly, so x(c) + c = -(N_0 - c D_0) / (D_L K + D_0): the c-dependence of the leading term is exactly
  -c. This is the shape a Bauer-Muir step by a constant r(n) would produce, and it is the natural start of
  an inductive proof (show the tail identity x(c) + c = ... satisfies the same recurrence in c). Not
  proved; an observation for the person who writes the proof.
- **Result of the PCF searches (2026-11-01): no new formula. Every hit is equivalent to a known one.** All hits are known or reducible. Next: M4 (automatic known-store match,
  Moebius/CMF equivalence) and bigger boxes with degree (6,3) for zeta(3), zeta(5).

## 9. Open questions

None at this time.

## Literature note (2026-11-02): Yamamoto, arXiv 2403.09729
Read by a subagent (Sections 1-2 verbatim, Section 3 summary only). It treats pi^2, log 2, Catalan,
zeta(2..7). It has NO continued fraction for sqrt(2)*log(1+sqrt(2)) and no -8n(n+u)/(6n+c) family.
Only related item: a series for log(1+sqrt(1+z^2)). So the u-family is still NOT found in this paper.
Level unchanged: numeric, unproved, not "new". LIReC / Ramanujan Machine DB still unchecked.

## Literature note (2026-11-02): LIReC database check
The user allowed read-only LIReC use. I ran SELECT queries only (public `spectator_public` account, read-only session).
- `pcf_canonical_constant` holds 827 polynomial continued fractions.
- I tried both (a, b) orders for every entry with polynomial degrees (2, 1).
- Class test (`pcf.normalize`): none matches a member of the sqrt(2)*log(1+sqrt(2)) u-family (u=1..4).
- Value test (PSLQ on [x*K, x, K, 1] at 45 digits): no entry relates to K = sqrt(2)*log(1+sqrt(2)).
- Result: not in LIReC. The family is still level `numeric`, unproved, NOT `checked`. OEIS and the paper literature are not fully checked, so the word "new" is still not allowed. Proof work is postponed (user decision).
- LIReC `constant` (926 rows) and `named_constant` (98 rows): no row has the value of sqrt(2)*log(1+sqrt(2)) (checked by 10-digit prefix). `relation` has 1868 rows but only over these constants, so it cannot hold a relation for K. Checked by SELECT only. OEIS is still unchecked.
- OEIS (2026-11-02, by search pages): digits of sqrt(2)*log(1+sqrt(2)) (1,2,4,6,4,5,0,4,8,0,2,8): 0 results. Digits of log 3: only A002391, no continued fraction in its name. A text search "continued fraction log(1+sqrt(2))" gave 13 hits; the 10 read are unrelated (A237841 is Ramanujan's AGM fraction, A181048/9 are series). 3 hits were not read.
- Summary of sources checked for the u-family: Cohen dictionary (only u=0), Yamamoto arXiv 2403.09729, LIReC (constants, PCFs, relations), OEIS, three web searches. No match. Status: "not found in the sources checked". It is still numeric and unproved, and the Ramanujan Machine site tables and the full paper literature are not exhaustively checked. Use the word "new" only as "possibly new, unproved".
- The 16 unverified log 3 / sqrt(2)*log(1+sqrt(2)) chain fractions (`data/candidates/log3_sqrt2_chain_check.json`): none has the normal form of any of the 827 LIReC PCFs. Status for all 16: numeric, unproved, "not found in LIReC and the dictionary". Not checked in OEIS or by proof.
- Ramanujan Machine site (2026-11-02): the Results page lists conjecture PDFs for e, pi, zeta(2), zeta(3), Catalan, log 2 and zeta orders only. None is for log 3, log(1+sqrt2) or sqrt2*log(1+sqrt2). The PDFs themselves (including `other.pdf`) and the community-suggestions page were NOT read, so this is a page-level check only.
- Ramanujan Machine `other.pdf` (read as text): 1 page, one entry only: 1/(1-log 2), a=3n^2+7n+4, b=-2n^2(n+1)^2. No log 3 or sqrt2*log(1+sqrt2). The community-suggestions page names only zeta(3), Hurwitz zeta, polylog and zeta families in its text; its formulas are images that I could not read.

## Refactor design (2026-11-02): constants first

The user chose design work only for this round.
`REDESIGN.md` now defines the constants scope, module duties, record formats,
check rules, migration steps, and acceptance tests. No code migration was made.
The proposed first steps are an asset backup and candidate/check records.
The single evidence level in section 3 remains in force.
A proposed stricter numeric check needs a versioned rule when code work starts.
Baseline: `OMP_NUM_THREADS=1 uv run pytest` passed all 38 tests in 86.67 seconds.
The candidate JSON files named in the experiment record are absent from the current tree.
Past experiment claims were not replayed in this round.

## Storage design (2026-11-03): fresh format

The user said to discard old data from the design scope.
The new format is defined in `docs/storage.md`. `REDESIGN.md` now follows that scope.
SQLite holds formal records. JSON and JSONL use the same record definitions for exchange.
Formula definitions, candidate statements, origins, and checks have separate records.
Exact integers and high-precision values use text in JSON to prevent precision loss.
There is no old-data import or compatibility work. No old files were deleted.
This update changes design documents only. No storage code was changed.


## Constants refactor (2026-11-03): implemented

- Saved the previous working code in `/tmp/genesis-before-refactor-20261103.tar.gz`.
  No commit or push was made. No old data was imported or deleted.
- Added stable Formula and Candidate definitions. Exact integer exchange uses decimal text.
  Source records and checks are appended. Failed candidates carry no automatic evidence level.
- Added SQLite schema v1, checked references and transactions, JSON/JSONL exchange, and
  content-addressed files. Old databases are rejected without modification.
- Replaced the 90 percent check with rule v1: actual residual digits must reach 200 and 400.
  Each tier starts with 30 guard digits and retries with 60. A residual still rounded to zero
  is inconclusive. Requested precision is never copied into a measured digits field.
  This rule is the current numeric acceptance rule for section 3.
- Connected constant vectors, coefficient boxes, Apery and general families, fast root families,
  and quadratic/linear scans to one worker scheduler. The parent saves checkpoints and results.
  Resume checks code, config, dependencies and rule versions. Time budgets are cumulative.
- Added run/resume, verify, report, import, export and known-hint commands.
  Dashboard and reports use one read-only query service. Reports retain failure history.
- Dictionary hints retain source hashes and parameter ranges. They do not grant known.
  Proof replay, exact equivalence certificates, literature review and CMF run drivers remain
  outside this refactor. No new formula is claimed.
- Full pytest: 76 passed in 100.05 seconds. Ruff and mypy passed; core strict mypy passed.
- `pre-commit run --all-files` cannot enumerate files with this host's old Git
  (`git ls-files --deduplicate` is unsupported). The same hooks were run with an explicit list
  of all tracked and untracked project files. This includes the new implementation files.

## First post-refactor experiment (2026-11-03)

- Environment check passed. Full pytest: 76 passed in 103.86 seconds.
- Relation control run `2fead716-f0ec-4bfe-b5c4-6d0aba543bac` recovered
  `4 atan(1/2) + 4 atan(1/3) - pi = 0`. Actual residual digits: 261 and 461.
- Research config: `configs/artanh_shift_family.yaml`. Target:
  `K = sqrt(2)*log(1+sqrt(2))`. Numerators are `+-c*n*(n+u)`, c=1..8,
  u=0..6. Denominators are `lead*n+offset`, lead=1..6, offset=-25..25.
  Fast relation table coefficient bound: 12. PSLQ coefficient bound: 1000000.
  This finite filter can miss larger-coefficient relations.
- Run `2f788403-823b-427b-978e-236931ed2ad6`: completed in 17.51 seconds,
  56 search tasks and 7 check tasks. Six candidates passed rule v1.
  One candidate stayed inconclusive because its 200-digit residual rounded to zero
  after retry. It has no evidence level.
- Five passing candidates have dictionary index hints. They remain numeric;
  no exact equivalence certificate was replayed.
- One passing candidate has no dictionary hint: a(n)=-8n(n+1), b(n)=6n+7,
  x=a(1)/(b(1)+a(2)/(b(2)+...)), with x*K-2*x+7*K-10=0.
  Actual residual digits: 231.37 and 461.18. This reproduces the historical
  u-family, not a new discovery. The inconclusive candidate uses b(n)=6n+5.
- No extension to u=5 or u=6 was found by this finite filter. This does not rule
  out such relations. No proof or new literature review was done.
- Database, report, dictionary hints and static dashboard are under
  `results/artanh_shift_family/`. No old data was imported. No commit was made.

## Zero residual retry update (2026-11-03)

- Numeric rule v2 keeps the 200/400 digit thresholds. When a residual remains
  zero after 30/60 guard digits, retry with 90/120 guard digits. Only a measured
  nonzero residual can pass. Persistent zeros remain inconclusive.
- The current evaluators have no proved error bound. A zero residual alone does
  not supply a digit lower bound. No lower bound is fabricated from requested dps.
- Rule v1 records remain readable and unchanged. New checks and run manifests
  use rule v2. Resume rejects runs that use a different check rule.
- Replayed candidate `sha256:22928e8451f4db198c8b79dd7d3c53969825344017d71566b33efbd8b5b77ae5`.
  Run `d1e38fca-45a2-4992-be9d-e2fa4a17bba7` passed: 291.41 measured digits at
  290 working dps, and 461.19 measured digits at 460 working dps.
  The earlier inconclusive check remains in its history.
- Added a regression for zeros that resolve at higher precision. Kept the
  persistent-zero and failed-evaluation controls. Related tests: 37 passed.
- Full pytest: 77 passed in 96.78 seconds. Ruff format/check, mypy and strict core
  mypy passed. JSONL export/import preserved rule v1/v2 history and the new
  290-dps measurement. Reports and dashboard were updated. No commit was made.

## Check outcome labels (2026-11-03)

- Reports and dashboard now show the cause when a numeric check is incomplete.
  A zero residual reads "残差为零，位数未测得". A depth limit has a separate label.
  The stored status and evidence rules do not change.
- Query results include display labels for checks and precision tiers. The
  dashboard shows them before its expandable record details.
- Verified the labels on the retained zero-residual history and regenerated the
  report and dashboard. No numerical experiment was rerun for this display change.
- Full pytest: 77 passed in 99.00 seconds. Ruff and mypy passed, including strict
  core checks. No commit was made.

## Relation labels (2026-11-03)

- The user chose only `numeric`, `known`, `proved`, `checked` for relation labels.
  Each relation keeps exactly one current evidence level.
- Dashboard entries show that level. Numerical measurements and check history
  are in expandable details in the dashboard and Markdown report.
  Check outcome descriptions remain details, not extra relation labels.
- Full pytest: 77 passed in 102.39 seconds. Ruff and mypy passed, including
  strict core checks. Updated the current experiment report and dashboard.

## Targeted extension experiment (2026-11-03)

- No source change was needed to start a numeric discovery run. Added
  `configs/artanh_extension.yaml`: root shifts u=2..12, c=1..8, denominator
  lead=1..6, offset=-60..60, fast table bound 16, four workers.
- Run `bcf57649-159a-48d3-a07e-638398013066` completed 88 search tasks and
  one check task in 26.41 seconds. Target: K=sqrt(2)*log(1+sqrt(2)).
- One relation passed rule v2: a(n)=-2n(n+2), b(n)=4n+6,
  x*K-2*x+6*K-8=0. Measured residual digits: 231.44 and 432.32.
  Level: numeric. The dictionary gives a possible match without a certificate.
- No u=5..12 member passed the finite search filter. This does not exclude
  relations with coefficients outside the filter or slower convergence.
- Reports, database, dictionary hint and dashboard are under
  `results/artanh_extension/`. No new formula is claimed.
- Full pytest: 77 passed in 97.48 seconds. No source code was changed.
  No commit or push was made.

## Code review changes (2026-11-03)

- Numeric rule v3 retains the 200/400 digit thresholds and zero-residual retries.
  PCF evaluation now compares depths N/2, N-1 and N with exact integers.
  A regression has even-depth agreement beyond 50 digits but adjacent disagreement
  greater than 0.01. The new check rejects that estimate.
- Positive constant PCF coefficients have exact rational intervals for their limits.
  Endpoints are rounded outwards with integer arithmetic before storage.
  A large-coefficient regression checks the integer-to-text boundary.
  Other families still have no proved error bound. These intervals do not bound
  rounding in the remaining candidate calculation or prove a target relation.
- Added constant scaling certificates. Replay checks every polynomial coefficient
  and the affine value map, including rational start values and negative scales.
  The parent storage service saves the certificate and its content hash.
  JSON/JSONL import replays the identities. Changed certificates are rejected.
  This method does not grant known or proved. General transformations and complete
  dictionary equivalence chains remain open.
- Numerical checks now use typed Measurement and EvaluationRecord objects.
  Dictionary conversion occurs at the storage boundary. Incomplete tiers cannot
  contain measured residuals or digits. The exchange fields remain unchanged.
- Random negative controls now use 256-bit integers at stated precision.
  Added false near-relations at both thresholds and a large-cancellation control.
- New manifests separate the source/build hash from the full code archive.
  Unrelated configuration files no longer block resume. The selected configuration,
  source, build files, dependencies and check rule must still match.
- Rule v1/v2 history remains readable. A JSONL regression retains rules v1/v2/v3.
  No stored research result was changed. No discovery campaign was run.
- Full pytest: 96 passed in 103.16 seconds. Ruff format/check and project mypy passed.
  Strict core mypy passed. No commit or push was made.

## Workspace cleanup (2026-11-03)

- Saved the source, tests, configuration, documentation and known-formula files in
  `/tmp/genesis-before-cleanup-20261103.tar.gz` before removal.
- Removed `REDESIGN.md`. Its pre-refactor design is superseded by the implemented
  code and `docs/storage.md`. Earlier progress entries refer to that historical file.
- Removed the unused partial extract `data/known/cohen_dictionary_entries.txt`
  and the old-format `data/known/pcf.json`. The full Cohen dictionary remains.
  Earlier formula-source notes remain in this plan. No old data was imported.
- Removed unused `constant_vector`, `agree_digits`, `poly_text` and the `Level` enum.
  Kept the CMF research tools and every existing test and experiment configuration.
- Reduced `.gitignore` from 228 to 45 lines for the current project.
  Checked that source, tests, configuration, documentation and dictionary files
  remain visible to Git. Removed stale engineering status notes from AGENTS.
- Cleared 9 generated cache directories, including bytecode from deleted search
  modules: 19,377,250 bytes. The environment, research sources and run outputs remain.
- Full pytest: 96 passed in 110.21 seconds. Ruff format/check and project mypy passed.
  Strict core mypy passed. No commit or push was made.

## Research folder merge (2026-11-03)

- Moved all 5 notes from `research_notes/` into
  `papers/AI mathematical discovery papers/`. There were no filename conflicts.
  Verified each moved file against its original SHA-256 digest and the backup.
- Removed the empty `research_notes/` folder and `CHANGELOG.md` as requested.
  This plan remains the progress record. Updated the paper index, layout rule
  and ignore rules for the merged folder.
- Backup: `/tmp/genesis-before-research-merge-20261103.tar.gz`.
- Full pytest: 96 passed in 110.21 seconds. No source code or stored result changed.
  No commit or push was made.

## Non-homogeneous CMF pilot (2026-11-03)

- Added a bounded CMF generator to the shared experiment pipeline. The parent
  saves the exact polynomial pairs, sample seed, sample indices, derived PCFs,
  counts and source snapshot. Workers do not write files or database records.
- Sampling uses integer combinations of the exact linear nullspace basis.
  Each run samples 10,000 distinct combinations with coefficients -1..1 and
  seed 20261103. This samples basis coefficients, not polynomial coefficients.
- Exact checks reject pairs that fail the conjugacy identities. Filters remove
  homogeneous pairs and pairs that become homogeneous under integer coordinate
  shifts within -2..2. Shift deduplication has the same finite bound.
  PCF normal-form keys remain heuristic filters, without equivalence certificates.
- Derived diagonal polynomial recurrences have exact coefficient tests. Their
  independent initial values do not have a certified map to the CMF path value.
  Each target relation must pass the existing independent PCF checks.
- Control run `02d3626c-c58e-437b-8f01-7b7d5e55ce22` recovered a relation
  from the known zeta(3) field. Rule v3 measured 232.17 and 432.54 residual
  digits. The stored relation is numeric. It is a control, not a discovery.
- Degree-3 run `5bd158f9-dda2-4939-b7d4-a9ed9244636c`: 10,000 sampled
  vectors, 21 accepted fields, 36 retained PCFs, zero target candidates.
  One homogeneous vector was excluded; 9,978 failed conjugacy.
  Run time: 7.31 wall seconds and 7.08 CPU seconds.
- Degree-4 run `f3346638-8194-42a4-8185-db633fecd01b`: 10,000 sampled
  vectors, zero accepted fields. All failed conjugacy.
  Run time: 11.22 wall seconds and 10.20 CPU seconds.
- Audit: all 21 accepted degree-3 fields have no mixed monomials in either
  polynomial. All 36 retained PCFs failed the existing root/rate filter before
  PSLQ. None reached 30 digits of depth agreement in the independent diagnostic.
  The pilot did not test target relations for these fractions. Next proposal:
  solve the exact quadratic coefficient constraints while requiring mixed terms.
- Targets were Catalan's constant, zeta(3), and zeta(5). The relation coefficient
  bound was 1,000,000. The existing rate and depth filters remain in force.
  Zero candidates does not exclude relations outside these finite filters.
- Reports and search audits are in `results/cmf_control/`,
  `results/cmf_pilot_degree3/`, and `results/cmf_pilot_degree4/`.
  No new formula is claimed. No literature review was needed for a research hit,
  because the pilot produced no target candidate.
- Full pytest: 104 passed in 109.88 seconds. Ruff format/check and project mypy
  passed, including strict core checks. No commit or push was made.

## Exact CMF constraint search (2026-11-03)

- Added exact quadratic constraints in nullspace coordinates and complete
  prefix-block searches. Exact residual bounds remove impossible subtrees.
  Covered counts include those subtrees. They do not count individual numeric
  evaluations. Every accepted mixed pair passes exact conjugacy replay.
- Complete degree-3 radius-1 box: 4,782,969 coordinate assignments, no mixed pair.
  Complete degree-3 radius-2 box: 6,103,515,625 assignments, 166 mixed assignments
  (156 degree 2, 10 degree 3). These counts include signs and other duplicates.
- The radius-2 run found two zeta(3) relations. Rule v3 measured 232.01 and
  431.51 residual digits for both. An exact constant scaling certificate links
  the sign variants. Their common field matches Example 19(3) in arXiv
  2303.09318 with C=1 and a y-coordinate shift. The field identity is exact.
  A target value map is not certified. Both relations remain numeric.
- Complete degree-3 radius-3 box: 678,223,072,849 assignments, 14 mixed
  assignments of actual degree 3, all in the centered cubic form G_L.
  L is an integer from -3..3. No additional target candidate was found.
- Complete degree-4 radius-1 box: 3,486,784,401 assignments, no mixed pair.
  Complete degree-4 radius-2 box: 95,367,431,640,625 assignments. Its 166 mixed
  assignments all have lower degree. None has degree 4.
- The degree-2 radius-2 search against Catalan and four gamma-function targets
  covered 1,953,125 assignments. It retained 214 PCFs; 63 reached relation
  search. No target candidate was found under the current filters and bounds.
- Added exact cubic centering and scaling checks. A field match does not grant
  a relation evidence level. Added filter-stage counts and retained exclusions.
- The six runs used about 1,768 CPU seconds. All task blocks completed. Reports
  and audits are in results/cmf_constraints_*/ and results/cmf_constraints_report.md.
  Exploratory symbolic quartic calculations are saved separately. Completeness
  of those symbolic solver outputs is not certified. No theorem is claimed.
- Full pytest before the next generator integration: 121 passed in 118.89 seconds.
  Ruff format/check and project mypy passed, including strict core checks.
  No commit or push was made.

## Novelty standard update (2026-11-03)

- The user allowed an unpublished explicit formula from a known field, with
  its origin stated. Field membership alone no longer excludes such a result.
  This decision supersedes the earlier rule in section 2.2.
- Exact shifts, scaling, value maps, and literature matches still need separate
  records. A formula is not called new before the required literature checks.
  Numeric evidence remains separate from proof. Proof work is still postponed.
- Added a tested 3F2 contiguous-matrix construction for a broader rank-two CMF.
  Exact matrix compatibility, compound path order, recurrence coefficients and
  termwise reduction are checked. A target value map is not certified.
- The first proposed runs use a known Catalan trajectory as a control, followed
  by 53 symmetry-reduced direction choices. Each candidate must pass rule v3.

## Hypergeometric CMF direction search (2026-11-03)

- Integrated exact 3F2 parameter paths into the shared task pipeline. Each task
  saves its matrices, coefficient reductions, exclusions, screening stages and
  source commit. Independent PCFs still have no certified CMF value map.
- The known Catalan control first failed the coefficient bound. Its recurrence
  had an exact common scale of 262144. Removing that scale changes the PCF value
  by its reciprocal. The audit records this map. No numeric threshold changed.
- Control run b19b32fc-4a50-456f-8ff3-530f9ea443a4 passed rule v3 for
  2*x*G-14*G+13=0. Measured residual digits: 231.34 and 431.52.
- Direction run b9d6ff9e-2d99-46e0-ab13-5c6b96869ea2 completed 53 paths.
  29 paths built recurrences; 24 had a positive integer singularity.
  Seven candidates passed both precision checks. An exact scaling certificate
  links two sign variants. The seven records are not seven distinct discoveries.
- Positive direction run d1409954-4828-4367-b7d8-483e877b66b7 completed 72
  additional primitive directions with entries 0..2. It built 33 recurrences.
  Fifteen candidates passed both precision checks. One repeats an earlier result.
- These three runs used 486.24 CPU seconds. The common start is the published
  Catalan 3F2 construction. Each formula retains that origin. The finite Cohen
  index found no hint for the seven first-pilot candidates. Wider literature and
  database checks remain in progress. No formula is called new.
- Full pytest: 129 passed in 155.05 seconds. Ruff and project mypy passed,
  including strict core checks. No commit or push was made.
- Combined review: 22 distinct candidate records, including the control. Three
  exact sign certificates give 19 groups before other transformations. Measured
  second-tier residuals range from 431.34 to 491.49 digits. The finite Cohen
  index has no hint for any of the 22 records. LIReC read-only SELECT returned
  827 canonical PCFs; none matched the reduced rational recurrence coefficients
  under inferred rational index shifts. This does not cover all transformations.
- Two OEIS denominator-sequence queries returned no entry. DLMF 16.4(iv) cites
  Cuyt et al. (2008), pages 315-317. Springer returned a subscription preview;
  the full pages were not read. The novelty review remains incomplete.
  Combined report: results/pfq3_search_report.md.

## Supplied handbook pages and further source check (2026-11-03)

- The user supplied Cuyt et al. (2008), pages 315-317. Read all three pages and
  inspected their images. Text extraction corrupts minus signs. Transcribed
  equations 15.6.4-15.6.7 from the images. Retained the PDF and its SHA-256 hash.
- Compared both two-step contraction phases with all 22 numeric candidates.
  The finite parameter set has 33 starts: the common start, its numerator
  permutations, and single-coordinate offsets +/-1. Inferred rational index
  shifts from leading coefficients and replayed each full rational identity.
  No match in 5,720 nonsingular comparisons. Four odd-phase cases were singular.
  Exact recurrence replay passed for 24 base construction/phase cases.
  This finite test does not exclude general parameter families or accelerations.
- Found Ebisu and Iwasaki (2017), arXiv:1709.00159. Example 9.3 publishes the
  balanced direction (2,2,2;3,3). Targeted run
  35e96195-62f8-4da9-8682-853086a2a30b used 162.13 CPU seconds. It returned
  the same canonical PCF and candidate as the earlier (1,1,0;2,2) direction.
  No additional candidate. Saved construction provenance. Relation stays numeric.
- Full pytest: 129 passed in 158.12 seconds. No source code change was needed.
  No commit or push was made.
- Extended the 2017 source check to Table 2 and Theorem 1.1. Compared 18
  parameter starts and all three contraction phases with the 22 candidates.
  No match in 1,188 exact comparisons. All 54 contraction recurrences passed
  exact finite-depth replay. This is a finite check, not a family exclusion.
- The handbook phase invariants have quadratic growth for generic parameters.
  All 22 candidate invariants have finite nonzero limits. Rational index shifts
  and termwise scaling preserve this difference. Singular parameter cases and
  other transformations remain outside this generic exclusion.
- Attached the supplied PDF and bounded review artifacts to all four run
  databases. Literature attachments have unverified replay status. All relation
  records are unchanged. The supplied document is source material only.
- Closed the Catalan start under the stated Thomae transformation and all
  numerator and denominator permutations. Five symmetry-reduced states result.
  Two states have a numerator 1. Their six Table 2 parameter reductions gave
  no match in 396 exact comparisons. All 18 phase recurrences replayed.
  These comparisons do not cover general recurrence transformations.
- Located the publisher record and abstract for Denis and Singh (2000),
  Hypergeometric functions and continued fractions, FJMS 2(3), 385-400.
  The publisher download returned HTTP 200 with zero bytes. No full paper
  was obtained. This source check needs a copy of the paper. Access record:
  results/pfq3_DS00_access.json. No absence claim follows from the abstract.
- Rechecked all artifact hashes in the four run databases. All hashes match.
  Every relation still has numeric evidence. No commit or push was made.

## Research monitor and Sites export (2026-11-03)

- Added a research desk layout for the stored-results monitor. The default view
  shows the four Catalan runs and 22 unique candidates. Equations, fractions,
  measured residuals, origins, source reviews and the missing paper are visible.
- The local monitor polls records every 10 seconds. The Sites export is a dated
  snapshot. It has no connection to this machine. Times use Asia/Shanghai.
- Created private Site appgprj_6ae9a36143bc8191bce63933fd4b1e73. The user
  approved committing and pushing dashboard files to its separate repository.
  No research repository commit or push is authorized.
- Initial tests found an invalid monitor test setup with a one-item relation
  basis. Added the required second basis item. All result assertions remain.
  Full pytest: 131 passed in 155.92 seconds. Ruff and project mypy passed.
- HTTP checks passed for the local page and state endpoint. Snapshot counts
  and JavaScript syntax passed. Visual browser inspection is unavailable.
- Private publication succeeded. URL:
  https://genesis-research-desk-1103.twilight-snow.chatgpt.site
  Dashboard source commit: 2ae673db13793930184e65b9e0743aac1012c274.
  The research repository remains uncommitted. Publication record is in
  results/sites_monitor_publication.json. The hosted data is a dated snapshot.

## GitHub code preparation (2026-11-03)

- The user authorized a project code commit and push to GitHub.
- Excluded data/, results/ and papers/. These local folders are ignored by Git.
  The separate Sites checkout and its result snapshot are also excluded.
- Moved the dictionary setup note to docs/. The full source text stays local.
- Full pytest: 131 passed in 161.95 seconds. Ruff and mypy passed.
  All project hooks passed with the explicit project file list.
