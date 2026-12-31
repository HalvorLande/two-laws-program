#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
sh check.sh > "$tmp/lean"
diff -u lean_output.txt "$tmp/lean"
cat "$tmp/lean"
(cd ../global_deadlines && sh check.sh)
compare() {
  echo "Checking $1/$2"
  (cd "$1" && python3 "$2") > "$tmp/data"
  diff -u "$1/$3" "$tmp/data"
}
compare . switches.py switches.json
compare . four.py four.json
compare ../period_capacity check.py results.json
compare ../deadline_replay check.py results.json
compare ../deadline_replay routing.py routing.json
echo "All Lean builds and six exact output comparisons passed."
