#!/usr/bin/env bash
set -eu
root=$PWD
cd "$SOS_DIR"
lib=.lake/packages/CSDP/.lake/build/lib
lake env lean -j1 --load-dynlib="$lib/libcsdp.so" --load-dynlib="$lib/libcsdp_bridge.so" --load-dynlib="$lib/lean/CSDP_CSDP_Basic.so" --root="$root/lean-prototype" -o "$root/results/lean-pilot/Genesis.olean" "$root/lean-prototype/Genesis.lean"
