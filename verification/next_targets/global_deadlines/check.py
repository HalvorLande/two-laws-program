"""Exact small controls for GLOBAL.md. Standard Python. No downloads."""
from itertools import combinations, permutations, product
from math import comb
import json


def sweep():
    cursor = 0
    probes = {}
    start = 2**15
    deadline = 37
    for G in range(2, 17):
        probes[G] = range(start + G, start + G*1024 + deadline+1, G)
    for t in range(start*2 - 1):
        if t >= start:
            assert cursor == 2*start-2-t
            for grid in probes.values():
                if t in grid:
                    assert cursor-1 < start
        cursor = t+1 if not cursor else cursor-1
    return sum(map(len, probes.values()))


def addresses():
    rows = {}
    for G in range(2, 8):
        h = G - 2
        count = 0
        raw = even_delay = local_delay = 0
        for s in product((0,1), repeat=12):
            if any(len(set(s[t:t+G]))<2 for t in range(13-G)):
                continue
            count += 1
            for lab in (0,1):
                full, even, local = [{t:t for t,x in enumerate(s) if x==lab} for _ in range(3)]
                for t,x in enumerate(s):
                    if x != lab:
                        continue
                    if t:
                        for m in (full,even,local):
                            m.setdefault(t-1,t)
                    hidden = list(range(max(0,t-(G-1)),t-1))
                    assert len(hidden)<=h
                    ev = [j for j in hidden if j%2==0]
                    lc = [j for j in hidden if (t-j)%2==1]
                    assert len(ev)<=(h+1)//2 and len(lc)<=h//2
                    for table,slots in [(full,hidden),(even,ev),(local,lc)]:
                        for j in slots:
                            table.setdefault(j,t)
                for j in range(13-G):
                    raw = max(raw,full[j]-j)
                    assert full[j]-j<=G-1
                    if j%2==0:
                        assert even[j]-j<=G-1
                for j in range(1,14-G):
                    pair = (j-1,j)
                    ready = min(local.get(k,100) for k in pair)
                    assert ready <= j+G-2
                    local_delay = max(local_delay, ready-j)
                    # All even bits or all odd bits, plus the tally.
                    if j+G-1>=len(s):
                        continue
                    for i in range(j+1):
                        rdy = min(max([j]+[even.get(k,100) for k in range(i,j+1)
                                           if k%2==r]) for r in range(2))
                        assert rdy<=j+G-1
                        even_delay=max(even_delay,rdy-j)
        rows[G] = [count,raw,even_delay,local_delay]
        assert raw==G-1 and local_delay==G-2
        if G>=4:
            assert even_delay==G-1
    return rows


def act(A,B,w):
    effect = tuple(range(len(A)))
    for bit in w:
        f = B if bit else A
        effect = tuple(f[z] for z in effect)
    return effect


def central(p):
    A = [(i+p)%(p*p) for i in range(p*p)]
    B = [(i//p)*p+(i+i//p)%p for i in range(p*p)]
    return A,B


def words():
    # Two distinct reflections on a pentagon, both reversible.
    reflections = ([(-i)%5 for i in range(5)],[(1-i)%5 for i in range(5)])
    # Binary prefix tree with null state 7 at depth 3.
    sink = ([min(7,i*2+1) for i in range(8)],[min(7,i*2+2) for i in range(8)])
    for maps in (reflections,sink,central(2),central(3)):
        assert act(*maps,[0,1])!=act(*maps,[1,0])
    misses = [0,0,0]
    for n in range(1,10):
        outputs = [{},{},{}]
        for w in product((0,1),repeat=n):
            if n>=3:
                assert set(act(*sink,w))=={7}
            for j,maps in enumerate([reflections,central(2),central(3)]):
                key = (sum(w),w[::2])
                result = act(*maps,w)
                misses[j] += outputs[j].setdefault(key,result)!=result
    assert misses[:2]==[0,0] and misses[2]>0
    return misses


def conflict(x,y,p):
    for a in range(len(x)):
        cx = cy = vx = vy = 0
        for i in range(a,len(x)):
            if x[i]:
                vx = (vx+cx)%p
            else:
                cx += 1
            if y[i]:
                vy = (vy+cy)%p
            else:
                cy += 1
            if cx==cy and vx!=vy:
                return True
    return False


def spread(pairs):
    return sum((pair+(0,0) for pair in pairs),())


def chains(n):
    c = [[()]]
    for _ in range(n):
        out = []
        for ch in c:
            out.append([x+(0,) for x in ch]+[ch[-1]+(1,)])
            if len(ch)>1:
                out.append([x+(1,) for x in ch[:-1]])
        c = out
    assert len(c)==comb(n,n//2) and len(set(sum(c,[])))==2**n
    return c


def central_tests():
    orient = [(1,0),(0,1)]
    simple = [spread(ps) for ps in product(orient,repeat=3)]+[spread([(0,0),(1,1),(0,0)])]
    for p in range(2,14):
        assert all(conflict(a,b,p) for a,b in combinations(simple,2)) == (p not in (2,4))
    L = 8
    sub = []
    for ch in chains(L):
        for v,w in zip(ch,ch[1:]):
            assert sum(w)-sum(v)==1
            sub.append(spread([orient[x] if x==y else (0,0) for x,y in zip(v,w)]))
    assert len(sub)==2**L-comb(L,L//2)
    assert all(conflict(a,b,4) for a,b in combinations(sub,2))
    # Complement only hidden pairs.
    assert all(conflict(a,b,4) for a,b in combinations(
        [tuple(1-y if i%4<2 else y for i,y in enumerate(x)) for x in sub],2))
    total = 4**L + 2*len(sub)**2
    assert total > 2**(2*L+1)
    # Independent exhaustive check of the disjoint-train implication at L=2.
    sample = []
    for bits in product((0,1),repeat=8):
        a,b,c,d = [bits[i:i+2] for i in range(0,8,2)]
        sample.append((sum(bits),sum(bits[:4]),spread([a,b])+(0,0)+spread([c,d])))
    checked = 0
    for (t,u,x),(s,v,y) in combinations(sample,2):
        if t==s and u!=v:
            checked+=1
            assert conflict(x,y,4)
    return dict(train_choices=len(sub),clique=total,capacity=2**17,
                small_disjoint_checks=checked)


def permutation_tests():
    # A cyclic pointer and a one-bit toggle at position 0.
    exact = {}
    for n in range(2,10):
        mask=(1<<n)-1
        A = [(i*2&mask)+(i>>(n-1)) for i in range(mask+1)]
        B = [i^1 for i in A]
        assert sorted(A)==sorted(B)==list(range(mask+1))
        ans = set()
        for w in product((0,1),repeat=n):
            v=0
            for bit in w:
                v=(B if bit else A)[v]
            ans.add(v)
        assert len(ans)==2**n
        exact[n] = len(ans)
    return exact


def probes():
    def compose(f,g):
        return tuple(f[i] for i in g)
    survivors = [0,0,0,0]
    for G in range(3,9):
        for A,B,W in product(permutations(range(3)),repeat=3):
            if compose(A,B)==compose(B,A):
                continue
            survivors[0] += 1
            for k,j in enumerate((0,G,2*G+1)):
                T = W
                for _ in range(j):
                    T = compose(A,T)
                if compose(B,compose(T,A))!=compose(A,compose(T,B)):
                    break
                survivors[k+1]+=1
    assert survivors[2]>0 and survivors[3]==0
    return survivors


if __name__=='__main__':
    print(json.dumps(dict(probes=probes(),sparse_cursor_checks=sweep(),address_profiles=addresses(),
          parity_failures=words(),central=central_tests(),
          permutation_prefixes=permutation_tests()),indent=2))
