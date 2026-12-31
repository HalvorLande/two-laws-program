#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$L" -j1 Probes.lean > "$tmp/lean" || { cat "$tmp/lean"; exit 1; }
cat "$tmp/lean"
if grep -E 'warning:|error:|sorryAx' "$tmp/lean"; then exit 1; fi
python3 check.py > "$tmp/data"
diff -u results.json "$tmp/data"
