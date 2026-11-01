# AGENTS.md

GenesisDiscovery: a discovery engine for new equations and inequalities. Version 1 finds
integer relations among constants and formulas for constants (continued fractions, series).
Later versions add algebraic identities and inequalities on the same shared core.
`PLAN.md` is the plan and the progress record. Read it first.

## Layout
- `src/genesis/core/`: shared core (expressions, numerics, relation search, verification,
  equivalence, store, knowledge, run, report). No domain-specific code here.
- `src/genesis/domains/`: one package per domain (`constants`, `algebraic`, `inequality`).
- `src/genesis/cli.py`: the `genesis` command.
- `tests/`: pytest suite. Must pass before any change is reported as done.
- `configs/`: one YAML file per experiment family. `results/`: run outputs (git-ignored).
- `papers/`, `research_notes/`: source material (git-ignored).
- The pre-rewrite code and reports are on the local branch `legacy-2026-11`.

## Commands
- Set up: `uv sync`
- Test: `uv run pytest` (fast only: `uv run pytest -m "not slow"`)
- Lint and format: `uv run ruff format . && uv run ruff check .`
- Types: `uv run mypy`
- All hooks: `uv run pre-commit run --all-files`

## Rules
- Never call `eval`/`exec` on user or generated text. Parse with the core parser only.
- Accept/reject decisions use exact arithmetic (Fraction, sympy) or mpmath at stated precision.
  Float64 is only for finding candidates. Always recheck.
- Every relation has exactly one evidence level (see `PLAN.md` §3). Never merge levels.
- Do not loosen a tolerance, row count, or test fixture to make a test pass. Report the failure.
- Do not report a relation as new without a literature check. Say "unverified" otherwise.
- `src/genesis/core/` must pass `mypy --strict`.
- Do not commit or push unless asked.

## Environment
- Python 3.12, managed by `uv` (`.python-version`, `uv.lock`). Do not use the system Python 3.8.
- Shared machine: use at most 48 worker processes, and set `OMP_NUM_THREADS=1`.
- Stop background jobs by PID (`ps`, then `kill`), not `pkill -f`, which can match your own shell.
