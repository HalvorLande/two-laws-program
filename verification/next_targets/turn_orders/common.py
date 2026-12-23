"""Shared by the checks. The cursor follows the literal reset-or-step rule of FlatHistory.push."""
import json, os
os.environ.setdefault("OMP_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
def literal_audit(H):
    a = [0] * H; pos = 0
    for t in range(H):
        a[t] = pos - 1                 # event under the cursor, -1 = none
        pos = t + 1 if pos == 0 else pos - 1
    return a
def recurring(p):                      # residues of 2^k mod p that occur for arbitrarily large k
    x = pow(2, p, p); s = []
    while x not in s: s.append(x); x = 2 * x % p
    return s
def bad_residues(s):                   # two labs, periodic order: residues of events the other lab never learns
    p = len(s); P = recurring(p)
    return {r for r in range(p) if s[(r + 1) % p] == s[r] and all(s[(h - 3 - r) % p] == s[r] for h in P)}
def save(name, d):
    json.dump(d, open(os.path.join(HERE, name), "w"), indent=1); print(json.dumps(d)[:5000])
