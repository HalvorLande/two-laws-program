"""Which AdamW adjustment removes rule reversals? NumPy only, all 49 screened settings."""
from itertools import product
from multiprocessing import Pool

import numpy as np

from .common import load

X = np.array(list(product((-1., 1.), repeat=8)))
SEEDS = 6
VERSIONS = {"standard": (0, 0), "learning rate adjusted": (1, 0), "weight decay adjusted": (0, 1)}


def final_share(job):
    """Train on agreement cases. Return training fit and share of the rest following rule A."""
    (a, b, scale), version, seed, c = job
    fix_lr, fix_decay = VERSIONS[version]
    rule_a, rule_b = X[:, :a].prod(1), X[:, a:a+b].prod(1)
    x = X.copy()
    x[:, a:a+b] *= scale
    train = rule_a == rule_b
    xt, y = x[train], (rule_a[train]+1)/2
    rng = np.random.default_rng(7000+seed)
    p = [rng.uniform(-1, 1, (8, 64))/np.sqrt(8)*c, rng.uniform(-1, 1, 64)/np.sqrt(8)*c,
         rng.uniform(-1, 1, 64)/np.sqrt(64)/c, np.array(rng.uniform(-1, 1)/np.sqrt(64))]
    m, v = [0*q for q in p], [0*q for q in p]
    for t in range(1, 801):
        h = xt@p[0]+p[1]
        z = np.maximum(h, 0)
        d = (1/(1+np.exp(-(z@p[2]+p[3])))-y)/len(y)
        dh = np.outer(d, p[2])*(h > 0)
        for i, (g, s) in enumerate(zip([xt.T@dh, dh.sum(0), z.T@d, d.sum()],
                                       [c, c, 1/c, 1.], strict=True)):
            lr, decay = .01*(s if fix_lr else 1), .1/(s if fix_decay else 1)
            p[i] = p[i]*(1-lr*decay)
            m[i], v[i] = .9*m[i]+.1*g, .999*v[i]+.001*g**2
            p[i] = p[i]-lr*(m[i]/(1-.9**t))/(np.sqrt(v[i]/(1-.999**t))+1e-8)
    follows = ((np.maximum(x@p[0]+p[1], 0)@p[2]+p[3]) > 0) == (rule_a > 0)
    return follows[train].mean(), follows[~train].mean()


if __name__ == "__main__":
    key = lambda cell: tuple(cell["setting"][k] for k in ("a", "b", "scale"))
    settings = [key(c) for c in load("selection/receipts/screen.json")["cells"]]
    chosen = {key(c) for c in load("selection/receipts/pairs.json")["cells"]}
    jobs = list(product(settings, VERSIONS, range(SEEDS), (1/8, 8)))
    with Pool(3) as pool:
        r = np.array(pool.map(final_share, jobs, chunksize=8))
    r = r.reshape(len(settings), len(VERSIONS), SEEDS, 2, 2)
    share, picked = r[..., 1], np.array([s in chosen for s in settings])
    print(f"{len(settings)} settings, {picked.sum()} selected, lowest training fit {r[..., 0].min():.0%}")
    flips = np.abs(share[..., 0]-share[..., 1]) == 1
    for i, version in enumerate(VERSIONS):
        print(f"{version}: complete reversals in selected {flips[picked, i].sum()}/{picked.sum()*SEEDS}, "
              f"others {flips[~picked, i].sum()}/{(~picked).sum()*SEEDS}, all {flips[:, i].sum()}/{len(settings)*SEEDS}")
