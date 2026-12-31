"""Exact arithmetic and direct protocol checks for the two distinct services."""
from collections import deque
from fractions import Fraction
from itertools import product
import json

N = 1228
C = 21


def verify_map(f):
    # Translation by two preserves these graphs, so two origins suffice.
    assert sorted(f) == list(range(N))
    assert all(f[(x+2)%N] == (f[x]+2)%N for x in range(N))
    assert all(f[f[(x+1)%N]] == (f[f[x]]+1)%N for x in range(N))
    assert any(f[(x+1)%N] != (f[x]+1)%N for x in range(N))
    inverse = [0]*N
    for x, y in enumerate(f):
        inverse[y] = x
    distances = []
    for start in (0, 1):
        todo = deque([start])
        d = {start: 0}
        while todo:
            x = todo.popleft()
            for y in ((x+1)%N, (x-1)%N, f[x], inverse[x]):
                if y not in d:
                    d[y] = d[x]+1
                    todo.append(y)
        assert len(d)==N
        distances.append(max(d.values()))
    return distances


def reports(q, visits):
    # Direct enumeration of the bit labels on a path and one return arc.
    result = {}
    for labels in product((0, 1), repeat=q):
        for r in range(q):
            x, seen = 0, []
            for _ in range(visits):
                seen.append(labels[x])
                x = x+1 if x+1<q else r
            result[tuple(seen)] = labels, r
    return result


def simulate(codes):
    # Fixed code book indexed by the 10 retained bits. No external visit number
    # at the sender. Store the first 10 payload bits at the receiver and on
    # the final visit overwrite with the decoded receipt.
    book = sorted(codes)[:1024]
    decoder = {word: i for i, word in enumerate(book)}
    assert len(decoder) == 1024
    for data, word in enumerate(book):
        labels, r = codes[word]
        state, rx = 0, ()
        for t in range(21, 150):
            if t not in (22, 24, 27, 31, 34, 59, 73, 75, 89, 101, 149):
                continue
            bit = labels[state]
            state = state+1 if state<7 else r
            assert 0 <= state < 8
            if t < 149:
                rx = rx + (bit,)
            else:
                assert len(rx)==10 and decoder[rx+(bit,)]==data
    return len(book)


def price(gain, bits, h):
    return Fraction(gain*C*N, C*N+bits*h)


def run():
    a = [(615*x+324)%N for x in range(N)]
    b = [(x+(61 if x%2 else 87))%N for x in range(N)]
    assert all((a[(x+1)%N]-a[x]-1)%N == N//2 for x in range(N))
    assert verify_map(a)==[18,18] and verify_map(b)==[13,13]
    # Actual G=4 visits in a long downward cursor sweep.
    # Vary only positions one and two after each early visit.
    pos = [0]
    for t in range(256):
        pos.append(t+1 if not pos[-1] else pos[-1]-1)
    first, gaps = 128, 8
    t = first+4*gaps
    visits = list(range(first, t+1, 4))+[t+4,t+8,t+9]
    hidden = {u+j for u in visits[:gaps] for j in (1,2)}
    assert all(not {u,u-1,pos[u]-1} & hidden for u in visits)
    assert all(u+4 not in visits or all(u+j not in visits for j in (1,2,3))
               for u in [t,t+4,t+9])
    assert len(hidden) > len(visits)
    # 2^16 possible histories vs 2^12 payloads. Up to the probes'
    # last visit, all earlier symbols before first were fixed by causality.
    k = 258
    g = {'commuting':589,'central':price(596,1,k),'noncentral_4':price(601,4,k),
         'other_upper':price(608,9,k),'bundle_upper':Fraction(613,2)}
    assert g['central']>589>max(g['noncentral_4'],g['other_upper'],g['bundle_upper'])
    assert max(price(596,1,N),price(601,4,N),price(608,9,N))<589
    lengths = {f'{q}/{d}':len(reports(q,d)) for q in (4,8,10) for d in (10,11)}
    assert lengths['8/10'] < 1024 <= lengths['8/11'] and lengths['4/11'] < 1024
    assert lengths['10/10']==1024
    assert 3**7>2**11
    ok = simulate(reports(8,11))
    switches = [h for h in range(1,N+1) if price(601,14,h)<589<price(601,13,h)]
    assert switches==[38,39,40]
    return dict(n=N,c=C,global_case=dict(holders=k,probe_visits=visits,
        variable_bits=len(hidden),scores_D3={x:str(y) for x,y in g.items()},
        central_diameters=verify_map(a)),local_case=dict(holders=39,
        messages_by_states_visits=lengths,roundtrips=ok,noncentral_diameters=verify_map(b),
        scores=[str(price(601,c,39)) for c in (14,13)],switch_holders=switches))


if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
