#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=${TARGETS:-$(cd .. && pwd)}
if [ -z "${TARGETS:-}" ] && [ ! -f "$src/turn_orders/TurnOrders.lean" ]; then
  src="$HOME/two-laws-program/verification/next_targets"
fi
lean=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean}
cp "$src/turn_orders/TurnOrders.lean" ../replay_followup/Local.lean ../replay_followup/Sight.lean "$tmp/"
(cd "$tmp" && export LEAN_PATH="$tmp" && "$lean" -o TurnOrders.olean TurnOrders.lean >/dev/null && "$lean" -o Local.olean Local.lean >/dev/null && "$lean" -o Sight.olean Sight.lean >/dev/null)
LEAN_PATH="$tmp" "$lean" Windows.lean
