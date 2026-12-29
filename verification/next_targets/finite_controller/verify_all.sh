#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for dir in . ../replay_algebra ../quote_minimality ../axiom_audit; do
  echo "Lean $dir"
  (cd "$dir" && sh check.sh) > "$tmp/lean" 2>&1 || { cat "$tmp/lean"; exit 1; }
  if grep -E 'warning:|error:|sorryAx' "$tmp/lean"; then exit 1; fi
  if test -f "$dir/lean_output.txt"; then diff -u "$dir/lean_output.txt" "$tmp/lean"; fi
done
(cd ../replay_algebra && python3 finite.py) > "$tmp/algebra"
diff -u ../replay_algebra/results.json "$tmp/algebra"
python3 controls.py > "$tmp/controls"
diff -u results.json "$tmp/controls"
(cd ../geometry_bridge && python3 check.py) > "$tmp/geometry"
diff -u ../geometry_bridge/results.json "$tmp/geometry"
echo "All three JSON results reproduced and Lean checks passed."
