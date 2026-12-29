"""Exact finite checks. Integer site labels, direct BFS, no project imports."""
from itertools import product, combinations
from collections import Counter
import json


def bfs(n, calls):
    dist = [-1]*n
    dist[0] = 0
    q = [0]
    steps = calls + tuple(-s for s in calls)
    for x in q:
        for a in steps:
            y = (x + a) % n
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                q.append(y)
    assert len(q) == n
    return dist


def extend(n, prefix):
    delays = {}
    for a in range(2, n//2+1):
        if a not in prefix:
            trial = prefix + (a,)
            delays[trial] = max(bfs(n, trial))
    return [w for w in delays if delays[w] == min(delays.values())]


def shell(k, d):
    if k == 1:
        yield (d,)
        if d:
            yield (-d,)
    else:
        for x in range(-d, d+1):
            for rest in shell(k-1, d-abs(x)):
                yield (x,) + rest


def test(n, calls, all_pairs=False):
    dist = bfs(n, calls)
    k = len(calls)
    site = lambda x: sum(a*b for a,b in zip(x, calls)) % n
    record = None
    # Every endpoint of (D+1)e1 has a representative of length ≤D.
    limit = 2*max(dist)+1
    worst = [0]
    for d in range(1, limit+1):
        minimum, witness = min((dist[site(v)], v) for v in shell(k, d))
        worst.append(max(worst[-1], d-minimum))
        if minimum == 0:
            record, s = witness, d
            break
    assert record is not None
    for r in range(s//2+1):
        assert worst[2*r] == max(0,4*r-s)
        if all_pairs:
            ball = [v for i in range(r+1) for v in shell(k,i)]
            labels = list(map(site,ball))
            assert (len(set(labels)) == len(labels)) == (2*r < s)
            shortcuts = 0
            extra_edge = False
            for (x,px),(y,py) in combinations(zip(ball,labels),2):
                direct = sum(abs(a-b) for a,b in zip(x,y))
                via = dist[(px-py)%n]
                shortcuts = max(shortcuts,direct-via)
                extra_edge |= (via == 1 and direct > 1)
            assert shortcuts == worst[2*r]
            assert ((len(set(labels)) == len(labels)) and not extra_edge) == (2*r+1 < s)
    # Cube of side h, included in ambient-isometric ball about origin.
    h = (s//4)//k
    if h:
        vertices = list(product((0,h), repeat=k))
        for a,b in combinations(vertices,2):
            assert dist[(site(a)-site(b))%n] == sum(abs(x-y) for x,y in zip(a,b))
    return dict(n=n,calls=calls,diameter=max(dist),s=s,relation=record,
                induced_radius=(s-2)//2,metric_radius=s//4,
                worst_induced_shortcut=worst[2*((s-2)//2)],cube_side=h)


def main():
    checks = Counter()
    for n in range(5,26):
        for k in (2,3):
            for rest in combinations(range(2,n//2+1),k-1):
                row = test(n, (1,)+rest, True)
                checks[f'{k}_calls'] += 1
                checks['unequal_radii'] += int(row['induced_radius'] != row['metric_radius'])
    first = extend(1009,(1,))
    assert first == [(1,320),(1,350)]
    second = [trail for s in first for trail in extend(1009,s)]
    other = extend(1228,(1,))
    detailed = [test(1009,w) for w in first+second]+[test(1228,w) for w in other]
    assert len(second) == 10
    assert {r['diameter'] for r in detailed if r['n']==1228} == {25}
    assert {r['s'] for r in detailed if r['n']==1009 and len(r['calls'])==2} == {44}
    cube = [r for r in detailed if len(r['calls'])==3]
    assert {r['diameter'] for r in cube} == {10}
    assert min(r['s'] for r in cube) == 11 and max(r['s'] for r in cube) == 16
    control = test(1009, (1,2))
    assert control['s']==3
    pair = ((-1,20),(2,-19))
    i,j = [ (x+320*y)%1009 for x,y in pair ]
    dist = bfs(1009,(1,320))
    assert dist[i]==dist[j]==21 and dist[(i-j)%1009]==2
    thresholds = {str(c):(7*c*1228)//589+1 for c in (11,21,84,85)}
    assert thresholds["11"]==161 and thresholds["21"]==307
    assert 589*(84*1228+307) < 596*84*1228
    assert 589*(84*1228+1228) > 596*84*1228
    print(json.dumps(dict(all_pairs=checks,selected=detailed,control=control,
                          chart_pair=pair,site_pair=[i,j],min_holders=thresholds),
                     sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
