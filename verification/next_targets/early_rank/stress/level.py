"""Follow-up chosen after challenge.py: what does rank LEVEL stand in for, and how does the rank fall differ by architecture?"""
from table import windows  # first: it limits threads

import numpy as np

from stress import B0, FILTERS, SETS, compare, fold_probs, line, matrix

W, F, none = windows(), FILTERS["F"], FILTERS["none"]
y = np.array([w["y"] for w in W])
print("Gain from rank level, MLP only, leave one setting out, filter F")
for tag, k in (("loss+time", B0), ("+width", B0+["width"]), ("+fraction", B0+["alpha"]), ("+decay", B0+["decay"]), ("+loss history, no settings", SETS["H"]),
               ("+all settings", SETS["B1"]), ("+settings+history", SETS["B2"])):
    line(tag, compare(W, F, fold_probs(W, k, none), fold_probs(W, k+["logK"], none), y))
N = [w for w in W if w["panel"] != "horizons"]
yn = np.array([w["y"] for w in N])
k = B0+["norm", "dnorm"]
line("+weight norm (two panels)", compare(N, F, fold_probs(N, k, none), fold_probs(N, k+["logK"], none), yn))
x = matrix([w for w in W if F(w)], ["logK", "C", "width", "alpha", "decay", "t", "age", "loss", "change"])
z = (x-x.mean(0))/x.std(0)
for j, n in ((0, "level"), (1, "500-step fall")):
    r2 = lambda c: 1-np.var(z[:, j]-z[:, c] @ np.linalg.lstsq(z[:, c], z[:, j], rcond=None)[0])
    print(f"share of variance in rank {n} explained linearly by settings {r2([2, 3, 4]):.2f}, by settings+loss+time {r2([2, 3, 4, 5, 6, 7, 8]):.2f}")
D = [w for w in windows(arch=None) if w["panel"] == "horizons" and w["dev"]]
for a in ("mlp", "transformer"):
    v = [w for w in D if w["arch"] == a]
    q = [w for w in v if F(w)]
    print(f"original fitting panel, {a}: windows {len(v)}, event rate {np.mean([w['y'] for w in v]):.2f}, median rank fall {np.median([w['C'] for w in v]):+.3f};"
          f" under F: windows {len(q)}, event rate {np.mean([w['y'] for w in q]):.2f}, median rank fall {np.median([w['C'] for w in q]):+.3f}")
