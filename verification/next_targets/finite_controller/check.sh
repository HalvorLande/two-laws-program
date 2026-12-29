#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
src=${TARGETS:-$(cd .. && pwd)}
if [ -z "${TARGETS:-}" ] && [ ! -f "$src/turn_orders/TurnOrders.lean" ]; then
  src="$HOME/two-laws-program/verification/next_targets"
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src/turn_orders/TurnOrders.lean" ../replay_followup/*.lean ../replay_algebra/Algebra.lean *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for m in TurnOrders Local Sight Capacity Bounded Algebra Thin Controller Growth Menu Advice Repeated; do
    "$L" -j1 -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
    cat "$m.log"
    if grep -E 'warning:|error:|sorryAx' "$m.log"; then exit 1; fi
done
