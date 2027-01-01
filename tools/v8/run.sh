#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export CARGO_BUILD_JOBS=12 RAYON_NUM_THREADS=8 OPENBLAS_NUM_PARALLEL=8
cargo build --offline --release -p discover --bin v8 -p verify --example v8_replay
mkdir -p results/v8
out=$(mktemp -d results/v8/replay.XXXXXXXX)
echo "Artifacts in $out"
for pass in first second; do
    python3 tools/v8/experiment.py "$out/$pass"
done
diff -r "$out/first" "$out/second"
python3 tools/v8/audit.py "$out/first"
python3 tools/v8/report.py "$out/first" > "$out/RESULTS.md"
cmp "$out/RESULTS.md" tools/v8/RESULTS.md
