"""Chronological permutation products. Compare every pair on five points."""
from itertools import permutations, product, combinations
from collections import Counter
from functools import lru_cache
import json


def mul(a,b):
    return tuple(b[i] for i in a)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def commute(a,b):
    return mul(a,b)==mul(b,a)


def sq(a,b):
    return commute(mul(a,a),b)


def tests(a,b):
    t = mul(inv(a),b)
    # Check the exceptional case without using the formulas for distances.
    u = [t]
    for _ in range(4):
        u.append(mul(mul(a,u[-1]),inv(a)))
    exceptional = u[4]==t and len(set(u[:4]))==4 and commute(t,u[1])
    letters = a,b
    @lru_cache(None)
    def action(w):
        return mul(action(w[:-1]), letters[w[-1]]) if w else tuple(range(len(a)))
    def conflict(x,y):
        for i in range(len(x)):
            if x[i]==y[i]:
                continue
            total = 0
            for j in range(i,len(x)):
                total += x[j]-y[j]
                if total==0 and action(x[i:j+1]) != action(y[i:j+1]):
                    return True
        return False
    test = (0,0,0,0,1,1,0,0,0,0)
    for i,j,k in product((0,1),repeat=3):
        if not conflict(test,(i,1-i,0,0,j,1-j,0,0,k,1-k)):
            return False,exceptional,conflict
    return True,exceptional,conflict


def run():
    counts = Counter()
    for a,b in product(permutations(range(5)),repeat=2):
        if commute(a,b):
            counts['commute']+=1
        elif sq(a,b) and sq(b,a):
            counts['both_squares']+=1
        else:
            if sq(b,a):
                a,b=b,a
            ok,special,_ = tests(a,b)
            assert ok or special,(a,b)
            counts['nine' if ok else 'two_trains']+=1
    assert sum(counts.values())==120**2
    # A rotates four register bits. T toggles one coordinate.
    a = tuple(((x<<1)&15)+(x>>3) for x in range(16))
    b = tuple(x^1 for x in a)
    ok,special,conflict = tests(a,b)
    assert not ok and special
    sample=[]
    for x in product((0,1),repeat=8):
        i,j,k,l,m,n,o,p=x
        sample.append((sum(x),sum(x[:4]),(i,j,0,0,k,l,0,0,0,0,m,n,0,0,o,p)))
    pairs=0
    for (r,u,x),(s,v,y) in combinations(sample,2):
        if r==s and u!=v:
            assert conflict(x,y)
            pairs+=1
    return dict(pairs5=dict(counts),register4_exception=special,train_pairs=pairs)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
