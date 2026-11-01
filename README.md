# GenesisDiscovery

A discovery engine for new mathematical equations and inequalities.

- **Version 1 (in progress):** integer relations among constants and new formulas for constants
  such as ζ(3), ζ(5) and Catalan's constant, in the spirit of the
  [Ramanujan Machine](https://ramanujanmachine.com/publications/).
- **Later:** algebraic identities and inequalities, on the same shared core.

Every result carries an evidence level: `candidate`, `numeric`, `equivalent_to_known`, `proved`,
`literature_checked`. A result is called new only after a literature check.

## Status

Rewrite started 2026-11-01. Milestone M0 (project skeleton) is done. See `PLAN.md`.

## Quick start

Requires [uv](https://docs.astral.sh/uv/). uv installs Python 3.12 for you.

```
uv sync
uv run genesis doctor
uv run pytest
```

## Development

```
uv run ruff format . && uv run ruff check .
uv run mypy
uv run pre-commit install    # run the checks on each commit
```

See `AGENTS.md` for the project rules.

## License

MIT. See `LICENSE`.
