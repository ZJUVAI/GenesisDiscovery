# GenesisDiscovery Plan: A Discovery Engine for Equations and Inequalities

Status (2026-11-01): plan agreed. **M0 done.** Next: M1.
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
| Conservative Matrix Field (CMF) | 2303.09318, PNAS 2024 (2308.11829), 2507.08138 | Equivalence test: a candidate that lies on a known CMF is not new. Also a generator of new families. |
| Euler PCF ↔ series conversion | 2308.02567 | Proof rule: reduce Euler-type PCFs to a sum, then prove the sum. |
| Hypergraph of constants (Ramanujan Library) | ICLR 2025 (2412.12361) | Knowledge store: constants are nodes, proven relations are edges. PSLQ over small subsets of nodes. |
| Formula harvesting and unification | NeurIPS 2025 (2502.17533) | Literature check: compare new results with a database of known formulas, by symbolic equivalence. |

## 3. Evidence levels (used everywhere)

Every relation carries exactly one level. Reports never merge levels.

| Level | Meaning | Requirement |
| --- | --- | --- |
| `candidate` | Found numerically | Float or low-precision match. Never reported as a result. |
| `numeric` | Strong numerical evidence | Holds at two precisions (default 200 and 400 digits) with fixed coefficients, and on fresh evaluation. |
| `equivalent_to_known` | Same as a known formula | Exact equivalence certificate to an entry in the known-formula store. |
| `proved` | Theorem | Exact certificate that replays (sympy / Fraction). |
| `literature_checked` | Novelty review done | Searched the store, LIReC, OEIS, DLMF, and the literature. Recorded where. |

The word "new" is used only for `literature_checked` results with no match. Otherwise: "unverified".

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
- Docs in `docs/`. Public API has docstrings. `CHANGELOG.md`, semantic versions.
- `AGENTS.md` updated for the new layout and Python 3.12.

## 6. Milestones

Each milestone ends with: tests pass, `ruff` and `mypy` clean, short note in this file.

| # | Milestone | Done when |
| --- | --- | --- |
| M0 | **Save and clean.** Save a snapshot of all current files (see §7). Delete the old code. Set up the `uv` project skeleton, tooling, empty package. | `uv run pytest` passes on the empty skeleton. Old work is recoverable from the snapshot. |
| M1 | **Core: expr + numeric + store.** Parser, canonical form, evaluation with precision tracking, SQLite store, run manifest. | Property tests for parse/print round trip. Known constants evaluate to 1000 digits. |
| M2 | **Core: relation + verify.** PSLQ, LLL, MITM, two-precision check, certificate replay framework. | Recovers 12 benchmark relations (log 2, π², Li₂(1/2), Apéry ζ(3), Catalan series). Zero hits on 100 random negative controls. |
| M3 | **Constants domain: PCFs.** PCF evaluation, convergence rate, δ fingerprint, MITM search over coefficient boxes, worker pool. | Recovers the known PCFs for e, π, log 2, ζ(3) (Apéry), G from the Nature paper. |
| M4 | **Equivalence + knowledge.** Möbius / scaling classes, index shifts, CMF membership test, known-formula store, dependency elimination. | All 7 legacy rounds' hits are classed `equivalent_to_known` automatically. |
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

## 9. Open questions

None at this time.
