#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=${TARGETS:-$HOME/two-laws-program/verification/next_targets}
lean=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src/turn_orders/TurnOrders.lean" "$tmp/"
(cd "$tmp" && "$lean" -o TurnOrders.olean TurnOrders.lean)
export LEAN_PATH="$tmp"
"$lean" -o "$tmp/Local.olean" Local.lean
"$lean" -o "$tmp/Sight.olean" Sight.lean
"$lean" Capacity.lean
"$lean" Bounded.lean
