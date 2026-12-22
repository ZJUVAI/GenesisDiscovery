#!/usr/bin/env bash
set -eu
root=$PWD
cd "$SOS_DIR"
lib=.lake/packages/CSDP/.lake/build/lib
export LEAN_PATH="$root/results/lean-pilot:${LEAN_PATH:-}"
lake env lean -j1 --load-dynlib="$lib/libcsdp.so" --load-dynlib="$lib/libcsdp_bridge.so" --load-dynlib="$lib/lean/CSDP_CSDP_Basic.so" "$root/$1"
