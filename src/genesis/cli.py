"""Command line entry point: `genesis`."""

from __future__ import annotations

import argparse
import platform
import sys
from collections.abc import Sequence
from importlib.metadata import PackageNotFoundError, version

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
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.command == "doctor":
        return _doctor()
    raise AssertionError(f"unhandled command {args.command!r}")


if __name__ == "__main__":
    raise SystemExit(main())
