#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=${TARGETS:-$(cd .. && pwd)}
if [ -z "${TARGETS:-}" ] && [ ! -f "$src/turn_orders/TurnOrders.lean" ]; then
  src="$HOME/two-laws-program/verification/next_targets"
fi
prev=${FOLLOWUP:-../replay_followup}
alg=${ALGEBRA:-../replay_algebra}
lean=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
tmp=$(mktemp -d "$PWD/.lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp "$src/turn_orders/TurnOrders.lean" "$prev"/Local.lean "$prev"/Sight.lean "$prev"/Capacity.lean "$prev"/Bounded.lean "$alg"/Algebra.lean Minimal.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in TurnOrders Local Sight Capacity Bounded Algebra Minimal; do
  "$lean" -j1 -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
  if grep -E 'sorryAx|warning:|error:' "$m.log"; then exit 1; fi
done
cat Minimal.log
