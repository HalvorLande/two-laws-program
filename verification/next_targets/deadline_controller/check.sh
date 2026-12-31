#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
src=${TARGETS:-$(cd .. && pwd)}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -f "$src/turn_orders/TurnOrders.lean" ]; then
  cp "$src/turn_orders/TurnOrders.lean" "$tmp/"
else
  git -C "${TWO_LAWS:-$HOME/two-laws-program}" show 7c42d604d9d982777e0403a597d13213155ce764:verification/next_targets/turn_orders/TurnOrders.lean > "$tmp/TurnOrders.lean"
fi
cp ../replay_followup/*.lean ../replay_algebra/Algebra.lean ../finite_controller/Thin.lean ../finite_controller/Controller.lean *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in TurnOrders Local Sight Capacity Bounded Algebra Thin Controller Deadline; do
  "$L" -j1 -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
  if grep -E 'warning:|error:|sorryAx' "$m.log"; then exit 1; fi
done
cat Deadline.log
