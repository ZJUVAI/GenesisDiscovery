#!/usr/bin/env bash
set -eu
d=results/lean-pilot
lean -j1 -c "$d/Discovery.c" lean-prototype/Discovery.lean
leanc -O3 "$d/Discovery.c" -o "$d/discover"
"$d/discover" 16 >"$d/lean-grid.jsonl"
target/release/examples/lean_pilot discover >"$d/rust-grid.jsonl"
