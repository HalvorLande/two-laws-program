"""A finite task, reciprocal register and survivor-only port stress test."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, sqrt, isclose


def gate(state, a, b):
    return max(a,b) if state else min(a,b)


def compose(state, triple, flipped=False):
    x,y,z = triple
    s = state ^ flipped
    return gate(s, gate(s,x,y), z)


def ladder():
    words = list(product((0,1), repeat=3))
    trials = list(product((0,1),words))
    truths = [int(any(t) if s else all(t)) for s,t in trials]
    def score(guess):
        return F(sum(guess(s,t)==v for (s,t),v in zip(trials,truths)),len(trials))
    best = max(score(lambda s,t: tab[words.index(t)]) for tab in product((0,1),repeat=8))
    learned = lambda s: gate(s,0,1)
    live = score(lambda s,t: compose(learned(s),t))
    lesion = score(lambda s,t: compose(learned(s),t,True))
    assert (best,live,lesion)==(F(5,8),1,F(1,4))
    # Each pair of independent state bits has a separating future query.
    signatures = {(gate(s,1,0), bool(d)) for s,d in product((0,1),repeat=2)}
    assert len(signatures)==4
    print("no-state optimum, reuse, inverted selector",best,live,lesion)
    for booked, stale, failure, authenticated in product((0,1), repeat=4):
        ledger = booked
        other_granted = not ledger
        mismatch = stale != ledger
        corrected = ledger if authenticated else stale
        act = "check" if not authenticated else ("reroute" if failure and corrected else "wait")
        assert other_granted == (not booked)
        if authenticated:
            assert (act=="reroute") == bool(failure and booked)
            assert (corrected != stale)==mismatch
        else:
            assert act=="check"
    print("commitment register and return-path checks passed")


def sample(rows):
    return [[F(comb(i,j)*comb(4-i,2-j),6) for j in range(3)] for i in rows]


def triangular(h):
    left = list(range(len(h)))
    while left:
        for j in range(len(h[0])):
            owners = [i for i in left if h[i][j]]
            if len(owners)==1:
                left.remove(owners[0])
                break
        else:
            return False
    return True


def conditional_port():
    h = sample([1,2,3])
    assert triangular(sample([0,2,4])) and not triangular(h)
    # Matching primal and dual. Sample acceptance by column, then decode column j as j.
    r = sqrt(2)
    eta = r/(1+r)
    keep = [1,1/r,1]
    weights = [1,3/r,1]
    primal = [row[i]*keep[i]/sum(a*b for a,b in zip(row,keep)) for i,row in enumerate(h)]
    dual = [max(w)/sum(w) for col in zip(*h) for w in [[x*y for x,y in zip(weights,col)]]]
    assert all(isclose(z,eta,abs_tol=1e-14,rel_tol=0) for z in primal+dual)
    for rows in combinations(range(5),3):
        assert triangular(sample(rows)) == (rows not in [(0,2,3),(1,2,3),(1,2,4)])
    print("survivor-only maximin with inputs 1,2,3",eta)


if __name__ == "__main__":
    ladder()
    conditional_port()
