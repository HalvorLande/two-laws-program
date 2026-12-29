"""Independent enumeration. Function outputs are tuples indexed by input site."""
import json
from itertools import product

def effect(word, pair, n):
    images = tuple(range(n))
    for bit in word:
        images = tuple(pair[bit][x] for x in images)
    return images

def run(n):
    maps = list(product(range(n), repeat=n))
    counts = dict(maps=len(maps), ordered_pairs=len(maps)**2, commuting=0,
                  equal=0, parity_replay=0, equal_tally_replay=0, no_tally_replay=0,
                  noncommuting_permutation_pairs=0)
    for a, b in product(maps, repeat=2):
        comm = all(a[b[i]] == b[a[i]] for i in range(n))
        counts["commuting"] += comm
        counts["equal"] += (a == b)
        counts["noncommuting_permutation_pairs"] += (not comm and len(set(a)) == len(set(b)) == n)
        counted = uncounted = parity = True
        for k in range(7):
            effects = {}
            for word in product((0, 1), repeat=k):
                effects.setdefault(sum(word),set()).add(effect(word, (a, b), n))
            counted &= all(len(values) == 1 for values in effects.values())
            uncounted &= len(set.union(*effects.values())) == 1
            for residue in (0,1):
                parity &= len({entry for s in effects if s % 2 == residue for entry in effects[s]}) <= 1
        assert parity == (comm and all(a[a[i]] == b[b[i]] for i in range(n)))
        counts["parity_replay"] += parity
        assert counted == comm
        assert uncounted == (a == b)
        counts["equal_tally_replay"] += counted
        counts["no_tally_replay"] += uncounted
    return counts

print(json.dumps({n: run(n) for n in (1, 2, 3)},indent=2))
