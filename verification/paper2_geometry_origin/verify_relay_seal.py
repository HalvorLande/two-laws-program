"""Exact real-qubit witness for relay_seal.md, with a protected reference.
Only branch blocks |bb><cc| on reference/path are occupied. No sampled data.
"""
from fractions import Fraction as F
from itertools import product

half = F(1, 2)
eye = ((1, 0), (0, 1))
xrot = ((0, -1), (1, 0))
rot = ((F(3,5), F(-4,5)), (F(4,5), F(3,5)))


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def act(matrix, vec):
    return tuple(dot(row,vec) for row in matrix)


def record(gates):
    state = (1,)
    for gate in gates:
        bit = act(gate, (1,0))
        state = tuple(a*b for a in state for b in bit)
    assert dot(state,state) == 1
    return state


def undo(gate, vec):
    # First record is the most significant qubit.
    h = len(vec)//2
    inv = tuple(zip(*gate))
    return tuple(a for row in inv for a in
                 (dot(row,pair) for pair in zip(vec[:h],vec[h:])))


def channel(gate, n, returned, survive):
    # Controlled rotations followed by inverses on exactly the returned bits.
    # Trace all record qubits using the full computational basis.
    states = []
    for g in (eye,gate):
        v = record([g]*n)
        for _ in range(returned):
            v = undo(g,v)
            assert not any(v[len(v)//2:])
            v = v[:len(v)//2]
        states.append(v)
    return tuple(tuple(half * dot(states[b],states[c]) *
                       (1 if b == c else survive) for c in range(2)) for b in range(2))


def bell(rho):
    return half * sum(map(sum,rho))


def records(rho):
    # Two complete early tests on the logical qubit, followed by either
    # future binary basis. Sum over all later outputs for each earlier y.
    for early in (eye,rot):
        for e in early:
            measured = dot(e,act(rho,e))
            for late in (eye, rot, xrot):
                assert sum(measured*dot(e,f)**2 for f in late) == measured


def tests():
    for g in (rot,xrot):
        q = g[0][0]
        for n in range(1,8):
            for returned in range(n+1):
                for survive in (0, F(2,3), 1):
                    rho = channel(g,n,returned,survive)
                    visibility = survive * q**(n-returned)
                    assert rho == ((half,half*visibility),(half*visibility,half))
                    assert bell(rho) == half*(1+visibility)
                    if not returned:
                        records(rho)
                    if returned == n:
                        assert 2*(1-bell(rho)) == 1-survive
    mixed = channel(xrot,1,0,0)
    assert channel(xrot,1,0,1) == mixed
    assert bell(channel(xrot,1,1,1)) == 1
    assert bell(channel(xrot,1,1,0)) == half
    # A future flag controlling prior dephasing gives different early data.
    early_gap = bell(channel(rot,1,0,1)) - bell(channel(rot,1,0,0))
    assert early_gap == F(3,10)
    print('Orthogonal label: equal early states, return gives 1 vs 1/2.')
    print('Finite overlap: future-selected pruning changes early Bell probability by', early_gap)
    print('210 exact Gram traces. All partial returns, 1..7 labels, 3 survival factors.')


def delayed_choice():
    # Matrix on |000>, |111> (reference, path, relay). Measure relay in X.
    # The unnormalized reference/path state for one outcome is half a block,
    # with a minus sign on the off-diagonal for the minus result.
    for s,sign in product((0,F(2,3),1), (1,-1)):
        raw = ((half*half, F(sign,4)*s),
               (F(sign,4)*s,half*half))
        prob = raw[0][0] + raw[1][1]
        assert prob == half
        corrected = tuple(tuple(x*(1 if i == j else sign)/prob
                                for j,x in enumerate(row)) for i,row in enumerate(raw))
        assert bell(corrected) == half*(1+s)
    print('One classical X report plus feedforward gives the full-return score.')


if __name__ == '__main__':
    tests()
    delayed_choice()
