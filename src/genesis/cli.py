"""Command line entry point: `genesis`."""

from __future__ import annotations

import argparse
import platform
import sqlite3
import sys
from collections.abc import Sequence
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path

from genesis import __version__

_DEPENDENCIES = ("mpmath", "sympy", "numpy", "pydantic", "pyyaml")


def _doctor() -> int:
    print(f"genesis-discovery {__version__}")
    print(f"python {platform.python_version()} ({sys.executable})")
    missing = 0
    for name in _DEPENDENCIES:
        try:
            print(f"{name} {version(name)}")
        except PackageNotFoundError:
            print(f"{name} MISSING")
            missing += 1
    return 1 if missing else 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="genesis", description=__doc__)
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("doctor", help="show the environment and check dependencies")
    run = sub.add_parser("run", help="run or resume a constants experiment")
    run.add_argument("config", type=Path, nargs="?")
    run.add_argument("--resume")
    run.add_argument("--store", type=Path)
    verify = sub.add_parser("verify", help="run a fresh candidate check")
    verify.add_argument("candidate_id")
    verify.add_argument("--store", type=Path, required=True)
    report = sub.add_parser("report", help="report a saved run")
    report.add_argument("run_id")
    report.add_argument("--store", type=Path, required=True)
    report.add_argument("--format", choices=("json", "markdown"), default="markdown")
    export = sub.add_parser("export", help="export formal records and files")
    export.add_argument("--store", type=Path, required=True)
    export.add_argument("--out", type=Path, required=True)
    export.add_argument("--format", choices=("json", "jsonl"), default="json")
    imp = sub.add_parser("import", help="import v1 exchange data")
    imp.add_argument("file", type=Path)
    imp.add_argument("--store", type=Path, required=True)
    known = sub.add_parser("known", help="look for possible dictionary matches")
    known.add_argument("candidate_id")
    known.add_argument("--store", type=Path, required=True)
    known.add_argument("--dictionary", type=Path, required=True)
    known.add_argument("--kmax", type=int, default=6)
    known.add_argument("--pmin", type=int, default=-3)
    known.add_argument("--pmax", type=int, default=5)
    dash = sub.add_parser("dashboard", help="serve or export the read-only dashboard")
    dash.add_argument(
        "--store", type=Path, default=Path("results"), help="database or results directory"
    )
    dash.add_argument("--out", type=Path)
    dash.add_argument("--host", default="127.0.0.1")
    dash.add_argument("--port", type=int, default=8765)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.command == "doctor":
        return _doctor()
    try:
        return _execute(args)
    except (ValueError, OSError, sqlite3.Error) as error:
        print(f"genesis: {error}", file=sys.stderr)
        return 2


def _execute(args: argparse.Namespace) -> int:
    import json

    from genesis import dashboard
    from genesis.core.report import markdown, query_run
    from genesis.domains.constants.config import load_config
    from genesis.domains.constants.experiment import replay, run_experiment
    from genesis.domains.constants.repository import Repository

    root = Path(__file__).resolve().parents[2]
    if args.command == "dashboard":
        if args.out:
            if args.out.resolve() == args.store.resolve():
                raise ValueError("dashboard output must not overwrite the database")
            args.out.write_text(dashboard.render(args.store), encoding="utf-8")
        else:
            dashboard.serve(args.store, args.host, args.port)
        return 0
    if args.command == "run":
        if bool(args.config) == bool(args.resume):
            raise ValueError("choose CONFIG or --resume RUN_ID")
        config = load_config(args.config) if args.config else None
        if args.resume and not args.store:
            raise ValueError("--resume requires --store")
        if args.store:
            path = args.store
        else:
            assert config is not None
            path = Path(config.workspace) / "discovery.sqlite"
    else:
        config, path = None, args.store
    if (
        args.command in {"verify", "report", "export", "known"}
        or (args.command == "run" and args.resume)
    ) and not path.exists():
        raise ValueError("database does not exist")
    try:
        if args.command == "run" and config is not None:
            config = config.model_copy(update={"workspace": str(path.parent.resolve())})
        with Repository(path, readonly=args.command in {"report", "export"}) as repo:
            if args.command == "run":
                run_id = run_experiment(repo, config, root, args.resume)
                print(run_id)
                return 0 if repo.store.get("run", id=run_id)["status"] == "completed" else 1
            if args.command == "verify":
                run_id, check_id = replay(repo, args.candidate_id, root)
                print(json.dumps({"run_id": run_id, "check_id": check_id}))
                return (
                    0
                    if check_id
                    and repo.store.get("numeric_check", id=check_id)["status"] == "passed"
                    else 1
                )
            if args.command == "report":
                report = query_run(repo.store, args.run_id)
                print(
                    json.dumps(report, ensure_ascii=False)
                    if args.format == "json"
                    else markdown(report)
                )
            elif args.command == "known":
                from genesis.domains.constants.known import lookup_hints

                print(
                    json.dumps(
                        lookup_hints(
                            args.candidate_id,
                            repo,
                            args.dictionary,
                            args.kmax,
                            args.pmin,
                            args.pmax,
                        ),
                        ensure_ascii=False,
                    )
                )
            elif args.command == "export":
                repo.export(args.out, args.format)
            elif args.command == "import":
                repo.import_file(args.file)
            else:
                raise ValueError("unknown command")
    except sqlite3.Error as error:
        raise ValueError(f"database error: {error}") from error
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
