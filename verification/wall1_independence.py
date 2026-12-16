"""Finite cross-checks for the flat Wall 1 history. Run with Python 3.10+.

The fixed founding judgments U₀ : U₁, 1 : U₀, ⋆ : 1 are unchanged throughout.
Only the changing record is represented here. The finite enumeration, replay
and query tests are external audits, outside the cost of a frontier update.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations, product
import json


Event = tuple[bool, bool, bool]
Word = tuple[bool, ...]
EVENTS = tuple(product((False, True), repeat=3))


@dataclass(frozen=True, slots=True, eq=False)
class Cell:
    bit: bool
    previous: Cell | None


@dataclass(frozen=True, slots=True)
class State:
    tip: Cell | None = None
    cursor: Cell | None = None


def read(cell: Cell | None) -> bool:
    return cell.bit if cell is not None else False


def append(state: State, event: Event) -> State | None:
    """Check two old cell views. Charge one new cell for a successful write."""
    last, audit, bit = event
    if last != read(state.tip) or audit != read(state.cursor):
        return None
    tip = Cell(bit, state.tip)
    cursor = state.cursor.previous if state.cursor is not None else tip
    return State(tip, cursor)


def positions(state: State) -> tuple[Cell, ...]:
    """Oldest first, for independent checks of immutable object identity."""
    cells = []
    node = state.tip
    while node is not None:
        cells.append(node)
        node = node.previous
    return tuple(reversed(cells))


def cursor_length(n: int) -> int:
    # In the chronological replay, resets are at lengths 1, 3, 7, 15, ...
    reset = (1 << ((n + 1).bit_length() - 1)) - 1
    return reset - (n - reset)


def replay(trace: tuple[Event, ...]) -> Word | None:
    """Rescan one event per position using only chronological array indices."""
    bits = []
    for n, (last, audit, bit) in enumerate(trace):
        c = cursor_length(n)
        if last != (bits[-1] if n else False) or audit != (bits[c - 1] if c else False):
            return None
        bits.append(bit)
    return tuple(bits)


def portfolio(bits: Word) -> set[tuple[int, ...]]:
    """Distinguish sealed tests extensionally on the tape and its one-bit flips.

    Each unary test compares an independently supplied bit to a stored bit.
    Each pair checks both matches. A test's signature lists the flips that
    changed its answer. Distinct signatures imply distinct Boolean functions.
    """
    indices = range(len(bits))
    flipped = [bits[:i] + (not bits[i],) + bits[i + 1:] for i in indices]
    signatures = set()
    for width in (1, 2):
        for slots in combinations(indices, width):
            def agrees(other: Word) -> bool:
                return all(bits[i] == other[i] for i in slots)

            assert agrees(bits)
            signature = tuple(i for i in indices if not agrees(flipped[i]))
            assert signature == slots and signature not in signatures
            signatures.add(signature)
    assert len(signatures) == len(bits) * (len(bits) + 1) // 2
    return signatures


def zero_trace(state: State, cells: tuple[Cell, ...]) -> tuple[Event, ...]:
    """Use the same future free bits for all histories. Observe forced fields."""
    n = len(cells)
    trace = []
    audited = set()
    for _ in range(2 * n + 2):
        if state.cursor is not None:
            audited.add(state.cursor)
        event = (read(state.tip), read(state.cursor), False)
        trace.append(event)
        state = append(state, event)
        assert state is not None
    assert set(cells) <= audited
    return tuple(trace)


def sufficient(gain: int, cost: int, rate: int = 1) -> bool:
    return gain > 0 and rate * gain >= cost


def moving_heads(limit: int) -> int:
    """Check an append head and two alternating scan heads without pointer jumps.

    Array offsets model physical head locations. The finite control reads
    the symbols under the heads and the left-end marker only. The formula
    for cursor_length is used exclusively in the independent assertions.
    """
    tape = [False]  # Root sentinel at position zero.
    loc = [0, 0]
    active = 0
    resets = 0
    # Deterministic stress input. Neither the controller nor the proofs
    # depend on this choice of marks.
    seed = 73
    for n in range(limit):
        seed = (1664525 * seed + 1013904223) & 0xffffffff
        fresh = bool(seed >> 31)
        old = loc.copy()
        i, j = active, 1 - active
        assert loc[i] == cursor_length(n) and sum(loc) == n
        e = tape[-1], tape[loc[i]], fresh
        assert e[:2] == (tape[n], tape[cursor_length(n)])
        tape.append(e[2])
        if loc[i] == 0:
            loc[j] += 1
            active = j
            resets += 1
        else:
            loc[i] -= 1
            loc[j] += 2
        assert all(0 <= x <= n + 1 and abs(x - y) <= 2 for x, y in zip(loc, old))
        assert loc[active] == cursor_length(n + 1)
    return resets


def check(depth: int) -> dict:
    if not __debug__:
        raise RuntimeError("Run without -O to enable the audit assertions.")
    if depth < 0:
        raise ValueError("Depth must be nonnegative.")

    # Depth bounds the prefixes. Examine the outgoing calls even at that depth.
    level = {(): (State(), (), set())}
    prefixes = eligible = malformed = nonprime = scan_cost = 0
    rival_pairs = 0
    horizons = []
    for n in range(depth + 1):
        assert len(level) == 2**n
        traces = set()
        visible = set()
        following = {}
        for bits, (state, history, old) in level.items():
            prefixes += 1
            cells = positions(state)
            assert tuple(cell.bit for cell in cells) == bits
            c = cursor_length(n)
            assert state.cursor is (cells[c - 1] if c else None)
            trace = zero_trace(state, cells)
            assert replay(history + trace) == bits + (False,) * (2 * n + 2)
            traces.add(trace)
            # Hide every field of the seal. A silent outcome is always
            # possible. At each visit the other outcome is possible just
            # when the audited bit is set, whatever the intervening marks.
            signatures = []
            future = state
            for t in range(n, 3 * n + 2):
                k = cursor_length(t)
                menu = {a and x for last, a, x in EVENTS
                        if append(future, (last, a, x)) is not None}
                assert False in menu
                if 0 < k <= n:
                    assert (True in menu) == bits[k - 1]
                    signatures.append(True in menu)
                future = append(future, (read(future.tip), read(future.cursor), False))
                assert future is not None
            visible.add(tuple(signatures))

            # An idle edit is the only strict prefix of a single write.
            assert not sufficient(0, 0)
            accepted = {}
            scores = set()
            for e in EVENTS:
                child = append(state, e)
                decoded = replay(history + (e,))
                if child is None:
                    assert decoded is None
                    malformed += 1
                    continue
                assert decoded == bits + (e[2],)
                assert positions(child) == cells + (child.tip,)
                assert child.tip is not None and child.tip not in cells
                assert child.tip.previous is state.tip
                fresh = portfolio(decoded)
                gains = fresh - old
                assert old < fresh
                assert gains == {(n,)} | {(i, n) for i in range(n)}
                accepted[e] = child
                # New unary tests count independent coordinates. Pair tests
                # supply more functions of those same coordinates.
                independent = sum(len(slots) == 1 for slots in gains)
                frontier = len(decoded) - len(bits)
                cost = len(history) + 1
                assert independent == frontier == 1
                assert sufficient(independent, frontier)
                assert sufficient(len(gains), cost)
                assert sufficient(independent, cost) == (n == 0)
                assert sufficient(independent, cost, rate=4) == (n < 4)
                scores.add((independent, frontier, len(gains), cost))
                eligible += 1
                scan_cost += cost
                if n < depth:
                    assert decoded not in following
                    following[decoded] = (child, history + (e,), fresh)

            # Both orientations have equal gain and cost. Changing the fresh
            # bit distinguishes the children and disjoins their next menus.
            assert {e[2] for e in accepted} == {False, True} and len(accepted) == 2
            assert len(scores) == 1
            menus = []
            for first, child in accepted.items():
                menu = {e for e in EVENTS if append(child, e) is not None}
                assert len(menu) == 2
                menus.append(menu)
                # Each valid two-write bundle has a sufficient proper prefix
                # at the original state. No further score can make it prime.
                for second in menu:
                    decoded = replay(history + (first, second))
                    assert decoded == bits + (first[2], second[2])
                    assert first in accepted and decoded[:-1] == bits + (first[2],)
                    nonprime += 1
            assert menus[0].isdisjoint(menus[1])

        # For a fixed future input word, the forced event trace is unique.
        # Distinct traces therefore certify distinct continuation languages.
        assert len(traces) == len(level)
        assert len(visible) == len(level)
        horizons.append(next(
            k for k in range(2 * n + 3)
            if len({t[:k] for t in traces}) == len(level)
        ))
        rival_pairs += len(level) * (len(level) - 1) // 2
        level = following

    assert prefixes == 2 ** (depth + 1) - 1
    assert (eligible, malformed, nonprime) == (2 * prefixes, 6 * prefixes, 4 * prefixes)
    assert scan_cost == sum((n + 1) * 2 ** (n + 1) for n in range(depth + 1))
    return {
        "three_head_steps": 100000,
        "bounded_motion_role_swaps": moving_heads(100000),
        "prefix_depth": depth,
        "prefixes_and_insufficient_idles": prefixes,
        "eligible_writes": eligible,
        "invalid_orientations": malformed,
        "nonprime_two_write_bundles": nonprime,
        "equal_length_pairs_separated": rival_pairs,
        "pairs_separated_with_only_joint_outcome": rival_pairs,
        "shortest_common_zero_horizon_by_length": horizons,
        "frontier_cells_charged": eligible,
        "replay_cells_charged": scan_cost,
        "independent_bits_per_write": 1,
        "distinct_test_gain_at_max_depth": depth + 1,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=12, help="Maximum prefix length (exponential work)")
    print(json.dumps(check(parser.parse_args().depth), indent=2))
