"""Exploratory receipt and price controls. All arithmetic exact."""
from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter
from math import gcd
from functools import lru_cache
import json

# Alphabet 0,1,2,3 is S,F,inverse(S),inverse(F).
def inverse(p):
    q=[0]*len(p)
    for x,y in enumerate(p):
        q[y]=x
    return tuple(q)

def compose(f,g):
    return tuple(f[j] for j in g)

def calls(n,u,v):
    a=tuple((i+1)%n for i in range(n))
    b=tuple((i+(v if i%2 else u))%n for i in range(n))
    return (a,b,inverse(a),inverse(b))

def outputs(ops, reps):
    @lru_cache(None)
    def effect(w):
        if not w: return reps
        return tuple(ops[w[-1]][x] for x in effect(w[:-1]))
    return effect

def hist(w):
    return tuple(w.count(c) for c in range(4))

def verify_signed(ops, reps, depth):
    # All interval lengths, both choices of parity for the first position.
    # Any subword of a longer archive is one of these words.
    effect=outputs(ops,reps)
    classes={}
    for n in range(depth+1):
        for w in product(range(4),repeat=n):
            value=effect(w)
            for p in (0,1):
                key=(p,hist(w),tuple(c%2 for c in w[p::2]))
                assert classes.setdefault(key,value)==value
    return len(classes)

def binary(ops, reps, depth):
    effect=outputs(ops,reps)
    total=0
    bad=[]
    for n in range(depth+1):
        words=list(product((0,1),repeat=n))
        blocks={sum(k,())+(0,)*(n%2) for k in product(((0,1),(1,0)),repeat=n//2)}
        assert len(blocks)==2**(n//2)
        clashes=0
        for x,y in combinations(words,2):
            conflict=any(sum(x[i:j])==sum(y[i:j]) and effect(x[i:j])!=effect(y[i:j])
                         for i in range(n) for j in range(i+1,n+1))
            if x in blocks and y in blocks: assert conflict
            if x[1::2]==y[1::2]: assert not conflict
            clashes+=conflict
            total+=1
        bad.append(clashes)
    return dict(pairs=total,conflicting_by_length=bad)

def balanced(ops):
    # Exactly k of each signed symbol. The two representatives suffice when
    # every generator commutes with the shift by two.
    @lru_cache(None)
    def values(h):
        if sum(h)==0: return {(0,1)}
        out=set()
        for i,k in enumerate(h):
            if k:
                prev=values(h[:i]+(k-1,)+h[i+1:])
                out.update((ops[i][x],ops[i][y]) for x,y in prev)
        return out
    sizes=[len(values((k,)*4)) for k in range(9)]
    return sizes

def central_family(p):
    # F(x)=(1+p)x on p^2 sites, central discrepancy of order p.
    m=p*p
    a=tuple((x+1)%m for x in range(m))
    b=tuple((x*(1+p))%m for x in range(m))
    act=outputs((a,b),tuple(range(m)))
    sizes=[]
    for n in range(9):
        groups=Counter()
        seen={}
        for w in product((0,1),repeat=n):
            h=sum(w)
            vec=tuple(sum(w[i:i+p])%2 for i in range(0,n,p))
            groups[h,vec]+=1
            key=tuple(x for i,x in enumerate(w) if i%p)
            for i in range(n):
                for j in range(i+1,n+1):
                    code=(key,i,j,sum(w[i:j]))
                    v=act(w[i:j])
                    assert seen.setdefault(code,v)==v
        for x,y in combinations(product((0,1),repeat=n),2):
            if sum(x)!=sum(y): continue
            if any((sum(x[i:i+p])-sum(y[i:i+p]))%2 for i in range(0,n,p)): continue
            assert any(sum(x[i:j])==sum(y[i:j]) and act(x[i:j])!=act(y[i:j])
                       for i in range(n) for j in range(i+1,n+1))
        sizes.append(max(groups.values()))
    if p>2:
        assert act((1,0,0))!=act((0,0,1))
    return sizes

def quartets():
    # Independent algebraic necessity check on every ordered pair in S4.
    ps=list(permutations(range(4)))
    count=Counter()
    for a,b in product(ps,repeat=2):
        if compose(a,b)==compose(b,a):
            count['commuting']+=1
            continue
        ok=all(compose(compose(x,x),y)==compose(y,compose(x,x)) for x,y in [(a,b),(b,a)])
        ops=(a,b,inverse(a),inverse(b))
        act=outputs(ops,tuple(range(4)))
        three=any(len({act(w) for w in permutations(triple)})==3 for triple in [(0,0,1),(0,1,1)])
        assert three != ok
        if ok:
            verify_signed(ops,tuple(range(4)),4)
            count['half_rate']+=1
        else: count['three_word_clique']+=1
    return count

def prices():
    out={}
    for price in (Fraction(1,100),Fraction(258,21*1228)):
        whole=596/(1+price)
        assert whole > max(589,608/(1+4*price))
        assert 589 > 608/(1+16*price)
        out[str(price)]=dict(length32_whole_central=str(whole),
                             length32_whole_other_bound=str(608/(1+4*price)),
                             length32_interval_noncommuting_bound=str(608/(1+16*price)))
    p=Fraction(1,84)
    assert Fraction(7,594)<p<Fraction(12,589)
    assert 601/(1+p)>max(589,608/(1+2*p))
    assert 589>max(601/(1+2*p),608/(1+3*p))
    out[str(p)]=dict(length3_optimum=str(601/(1+p)),
                     length3_other_bound=str(608/(1+2*p)),
                     length5_noncommuting_bound=str(max(601/(1+2*p),608/(1+3*p))))
    return out

def run():
    n=1228
    details={}
    for u,v in [(324,938),(87,61)]:
        ops=calls(n,u,v)
        assert all(f[(i+2)%n]==(f[i]+2)%n for f in ops for i in range(n))
        a,b,ai,bi=ops
        z=compose(compose(b,a),compose(bi,ai))
        assert all(z[i]==(i+(-1 if i%2 else 1)*(v-u))%n for i in range(n))
        order=n//gcd(n,u-v)
        assert all(compose(f,z)==compose(z,f) for f in (a,b))==(order==2)
        sizes=balanced(ops)
        assert sizes[8]>=min(order,9)
        details[str((u,v))]=dict(derived_order=order,balanced_histogram_sizes=sizes,
                            signed_classes=verify_signed(ops,(0,1),8),
                            binary=binary(ops,(0,1),8))
    return dict(permutations4=quartets(),ring=details,
                central_clique_sizes={p:central_family(p) for p in range(2,7)},prices=prices())

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
