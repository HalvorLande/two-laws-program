"""A20.2. Exact finite experiments for actuator_memory.md. Standard library."""
from fractions import Fraction as F
from itertools import product

BITS = (0, 1)


def bit(word, i):
    return (word >> i) & 1


def ask(model, mask, goal):
    return goal ^ ((model & mask).bit_count() % 2)


def probe(model, i, goal):
    action = ask(model, 1 << i, goal)
    pending = (model & ~(1 << i)) | (action << i)
    return action, (pending, i)


def receive(pending, echo):
    word, i = pending
    return word ^ (echo << i)


def direct(model, i, action, echo):
    prediction = bit(model, i) ^ action
    return model ^ ((prediction ^ echo) << i)


def can_serve(i, p, a, y):
    # Calibration action may be forced by intervention. The pending state
    # needs only the unprobed signs and the actually issued action.
    b = (p & ~(1 << i)) | (a << i)
    return receive((b, i), y)


def one_port():
    # Every pure stateless final response to the two possible goals.
    for law in product(BITS, repeat=2):
        assert sum(law[g] ^ p == g for p, g in product(BITS, repeat=2)) == 2
    # Literal unlabelled transducer. Slots are probe0/1, echo0/1, test0/1.
    rom = (((0, 0), (1, 1), (0, 0), (0, 1), (0, 0), (1, 0)),
           ((1, 1), (0, 0), (0, 1), (0, 0), (1, 1), (0, 1)))
    for m, g in product(BITS, repeat=2):
        a, q = probe(m, 0, g)
        assert rom[m][g] == (a, q[0])
        assert rom[m][2+g] == (0, receive((m, 0), g))
        assert rom[m][4+g] == (ask(m, 1, g), m)
    # All deterministic commands using the echo alone in a randomized
    # intervention. Action is independent and unobserved by the ablation.
    for law in product(BITS, repeat=4):
        assert sum((law[2*(a ^ p)+g] ^ p) == g
                   for p, a, g in product(BITS, repeat=3)) == 4
    for p, a, g in product(BITS, repeat=3):
        y = p ^ a
        assert (ask(a ^ y, 1, g) ^ p) == g
        assert (ask((1-a) ^ y, 1, g) ^ p) != g  # corrupt action copy only
        assert ((ask(y, 1, g) ^ p) == g) == (a == 0)
    print("K=1 | all 4 reactive laws and 16 echo-only laws 1/2 | copy 1 | inverted copy 0")


def audit(k):
    size = 1 << k
    states = range(size)
    # Compile a literal transition table for every legal phase and input.
    # State labels are m (ready) and (b,i) (waiting). Do not count a
    # physical phase bit: the current event type supplies the phase.
    queries, starts, finishes = {}, {}, {}
    for m in states:
        for i, g in product(range(k), BITS):
            starts[m, i, g] = probe(m, i, g)
        for x, g in product(range(1, size), BITS):
            queries[m, x, g] = ask(m, x, g)
        for j, y in product(range(k), BITS):
            finishes[(m, j), y] = receive((m, j), y)
    # Verify against direct update even for inconsistent sensor returns.
    for (m, i, g), (a, q) in starts.items():
        for y in BITS:
            assert finishes[q, y] == direct(m, i, a, y)
            assert bit(finishes[q, y], i) == (a ^ y)
    # Recover the full pending profile by the two possible echo continuations.
    waiting = {(finishes[(b, i), 0], finishes[(b, i), 1])
               for b in states for i in range(k)}
    assert len(waiting) == k*size
    assert {q for a, q in starts.values()} == set(product(states, range(k)))
    for p, i, a in product(states, range(k), BITS):
        assert can_serve(i, p, a, a ^ bit(p, i)) == p
    # Exhaust all hidden sign vectors and independently chosen pilot goals.
    trained = set()
    for p, goals in product(states, repeat=2):
        m = 0
        for i in range(k):
            a, q = starts[m, i, bit(goals, i)]
            m = finishes[q, a ^ bit(p, i)]
        assert m == p
        trained.add(m)
    assert len(trained) == size
    idle = set()
    for m in trained:
        idle.add(tuple(queries[m, 1 << i, 0] for i in range(k)))
        for x, g in product(range(1, size), BITS):
            # Independent implementation of the effect on arbitrary masks.
            hidden = sum(bit(m, j) for j in range(k) if bit(x, j)) % 2
            assert queries[m, x, g] ^ hidden == g
            # A rival plant agrees on basis masks yet inverts composites.
            if x.bit_count() > 1:
                assert queries[m, x, g] ^ hidden ^ 1 != g
    assert len(idle) == size
    # Sharp full-profile score with B carried bits after calibration.
    # Use truncation as an attaining code. No further feedback during scoring.
    for B in range(k+1):
        decoded = [m % (1 << B) for m in states]
        assert sum(w == m for m, w in enumerate(decoded)) == 1 << B
        if k == 6 and B == 5:
            misses = sum((w ^ m).bit_count() for m, w in enumerate(decoded))
            assert misses == 32 and F(k*size-misses, k*size) == F(11, 12)
    rows = len(queries)+len(starts)+len(finishes)
    assert rows == size*(2*(size-1)+4*k)
    print("K", k, "| ready", len(idle), "| pending", len(waiting),
          "| ROM rows", rows, "| test bits", len(queries))


def opacity():
    # 64 hidden states (high bit and low five), 32 readable messages.
    # Same compression, two permutations with opposite predictive properties.
    def profiles(step):
        out = [set() for _ in range(32)]
        assert sorted(step(w) for w in range(64)) == list(range(64))
        for w in range(64):
            out[w % 32].add(step(w) % 32)
        return set(map(len, out))
    assert profiles(lambda w: (w+1) % 64) == {1}
    assert profiles(lambda w: (w & 30) | ((w & 1) << 5) | (w >> 5)) == {2}
    print("5-bit view of 64 states | possible next reports per message 1 vs 2")


if __name__ == "__main__":
    assert __debug__
    one_port()
    for ports in range(1, 7):
        audit(ports)
    opacity()
