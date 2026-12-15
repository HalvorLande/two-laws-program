"""Reproduce the 160 matched initializations and both panels of scale.png on CPU."""
import argparse
import copy
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path
from statistics import mean

import torch
from torch import nn

CFG = dict(bits=8, hidden=64, updates=800, lr=.01, decay=.1, betas=(.9, .999),
           seeds_per_cell=16)
# Original setting ID, A bits, B bits, B input multiplier. IDs determine seeds.
PANEL = (
    (101, 1, 2, 1.5), (102, 1, 2, 1.75), (112, 1, 3, 5), (113, 1, 3, 6),
    (119, 1, 4, 5), (131, 2, 4, 2.5), (132, 2, 4, 3), (133, 2, 4, 5),
    (134, 2, 4, 6), (142, 3, 4, 1.25),
)
SCALES = {"small": .125, "base": 1., "large": 8.}


def deterministic():
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)


def task(spec):
    bits = torch.tensor(list(product((-1., 1.), repeat=CFG["bits"])))
    a, b = spec["a"], spec["b"]
    left = bits[:, :a].prod(1)
    right = bits[:, a:a+b].prod(1)
    bits[:, a:a+b] *= spec["scale"]
    return bits, left, right


def minimum_squared_norm(net):
    """Infimum under positive, independent per-unit rescaling."""
    incoming = torch.column_stack((net[0].weight, net[0].bias)).double().norm(dim=1)
    outgoing = net[2].weight.double().norm(dim=0)
    return float(2 * (incoming * outgoing).sum() + net[2].bias.double().square().sum())


@torch.no_grad()
def rescaled(net, c):
    if c <= 0:
        raise ValueError("ReLU requires positive scaling")
    other = copy.deepcopy(net)
    other[0].weight.mul_(c)
    other[0].bias.mul_(c)
    other[2].weight.div_(c)
    return other


def fit(net, x, y):
    opt = torch.optim.AdamW(net.parameters(), lr=CFG["lr"], betas=CFG["betas"],
                            weight_decay=CFG["decay"])
    target = (1+y)/2
    for _ in range(CFG["updates"]):
        opt.zero_grad(set_to_none=True)
        nn.functional.binary_cross_entropy_with_logits(net(x).flatten(), target).backward()
        opt.step()


def run(spec):
    x, a, b = task(spec)
    same = a == b
    n = CFG["seeds_per_cell"]
    start = 10000 + n * spec["index"]
    trials = []
    for seed in range(start, start+n):
        torch.manual_seed(seed)
        initial = nn.Sequential(nn.Linear(CFG["bits"], CFG["hidden"]), nn.ReLU(),
                                nn.Linear(CFG["hidden"], 1))
        with torch.no_grad():
            expected = initial(x)
            minimum = minimum_squared_norm(initial)
        trial = dict(seed=seed, minimum=minimum)
        for arm, c in SCALES.items():
            net = rescaled(initial, c)
            with torch.no_grad():
                if not torch.equal(expected, net(x)):
                    raise ValueError("unequal initial logits")
                if abs(minimum_squared_norm(net)-minimum) > 1e-10:
                    raise ValueError("orbit cost changed")
            fit(net, x[same], a[same])
            with torch.no_grad():
                pred = net(x).flatten().sign()
                if not torch.all(pred.abs() == 1):
                    raise ValueError("undefined binary prediction")
                trial[arm] = dict(fit=float((pred[same] == a[same]).double().mean()),
                                  share=float(((1+pred[~same]*a[~same])/2).mean()))
        trials.append(trial)
    return dict(setting=spec, trials=trials)


def flip(trial):
    pair = [trial[k] for k in ("small", "large")]
    low, high = sorted(x["share"] for x in pair)
    return all(x["fit"] == 1. for x in pair) and low <= .1 and high >= .9


def summarize(cells):
    rows = []
    for cell in cells:
        trials = cell["trials"]
        shares = {k: mean(t[k]["share"] for t in trials) for k in SCALES}
        rows.append(dict(**cell["setting"], **shares, flips=sum(map(flip, trials)),
                         failures=sum(t[k]["fit"] < 1 for t in trials for k in SCALES)))
    exact = sum({t["small"]["share"], t["large"]["share"]} == {0., 1.} and flip(t)
                for cell in cells for t in cell["trials"])
    return dict(cells=rows, exact=exact, flips=sum(c["flips"] for c in rows),
                failures=sum(c["failures"] for c in rows),
                shifts=sum(abs(c["small"] - c["large"]) >= .25 for c in rows))


def optimizer(net, scale):
    groups = []
    for params, s in ((list(net[0].parameters()), scale),
                      ([net[2].weight], 1/scale), ([net[2].bias], 1.)):
        groups.append(dict(params=params, lr=CFG["lr"]*s,
                           weight_decay=CFG["decay"]/s, eps=1e-8/s))
    return torch.optim.AdamW(groups, betas=CFG["betas"])


def comparison(x, a, b, trial, steps):
    torch.manual_seed(trial["seed"])
    initial = nn.Sequential(nn.Linear(CFG["bits"], CFG["hidden"]), nn.ReLU(), nn.Linear(CFG["hidden"], 1))
    models = {k: rescaled(initial, s) for k, s in SCALES.items()}
    opts = {k: optimizer(net, SCALES[k]) for k, net in models.items()}
    same = a == b
    train = x[same]
    target = (1+a[same])/2
    differences = 0
    worst = 0.
    for t in range(steps+1):
        outputs = {k: model(train if t < steps else x).flatten() for k, model in models.items()}
        with torch.no_grad():
            for k in ("small", "large"):
                if not torch.equal(outputs["base"], outputs[k]):
                    differences += 1
                    worst = max(worst, float((outputs["base"]-outputs[k]).abs().max()))
        if t < steps:
            for k, opt in opts.items():
                opt.zero_grad(set_to_none=True)
                nn.functional.binary_cross_entropy_with_logits(outputs[k], target).backward()
                opt.step()
    with torch.no_grad():
        if any(not torch.all(out.sign().abs() == 1) for out in outputs.values()):
            raise ValueError("undefined adjusted binary prediction")
        shares = {k: float(((1+out[~same].sign()*a[~same])/2).mean()) for k, out in outputs.items()}
    return dict(seed=trial["seed"], different_comparisons=differences, max_error=worst,
                shares=shares)


def run_compensated(cell):
    spec = cell["setting"]
    data = task(spec)
    rows = []
    for trial in cell["trials"]:
        row = comparison(*data, trial, CFG["updates"])
        if row["shares"]["base"] != trial["base"]["share"]:
            raise ValueError("baseline failed to replicate")
        rows.append(row)
    return dict(setting=spec, trials=rows)


def summarize_compensated(cells):
    rows = [r for cell in cells for r in cell["trials"]]
    return dict(triples=len(rows), comparisons=2*len(rows)*(1+CFG["updates"]),
                different=sum(r["different_comparisons"] for r in rows),
                max_error=max(r["max_error"] for r in rows),
                unequal_final_shares=sum(len(set(r["shares"].values())) > 1 for r in rows))


def draw(folder):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import PercentFormatter

    packets = [json.loads((folder / (stem+".json")).read_text())["cells"]
               for stem in ("pairs", "compensation")]
    ink, left, right = "#17334d", "#047969", "#b44722"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "text.color": ink, "axes.labelcolor": ink,
                         "xtick.color": ink, "ytick.color": ink})
    fig, axes = plt.subplots(1, 2, figsize=(11, 6.5), sharey=True)
    fig.subplots_adjust(left=.205, right=.965, bottom=.195, top=.735, wspace=.16)
    names = []
    for i, cell in enumerate(packets[0]):
        spec = cell["setting"]
        if packets[1][i]["setting"] != spec:
            raise ValueError("misaligned cells")
        names.append(f"{spec['a']} vs {spec['b']} bits     ×{spec['scale']:g}")
    for j, (ax, cells) in enumerate(zip(axes, packets)):
        ax.set_title(["Fixed AdamW settings", "Scale-adjusted AdamW"][j],
                     loc="left", fontweight="bold", color=ink, pad=12)
        for i, cell in enumerate(cells):
            trials = cell["trials"]
            if j:
                small, large = [mean(r["shares"][arm] for r in trials)
                                for arm in ("small", "large")]
            else:
                small, large = [mean(r[arm]["share"] for r in trials)
                                for arm in ("small", "large")]
            ax.plot([small, large], [i, i], lw=2.4, color="#9dafba", zorder=1)
            ax.scatter([small], [i], s=104, edgecolor=left, facecolor="white", lw=2, zorder=2)
            ax.scatter([large], [i], s=24, marker="D", color=right, zorder=3)
        ax.set_axisbelow(True)
        ax.grid(axis="x", color="#dfe7ec")
        ax.set_xlim(-.036, 1.036)
        ax.set_xticks([0., .25, .5, .75, 1.])
        ax.xaxis.set_major_formatter(PercentFormatter(1, decimals=0))
        ax.set_xlabel("Share following rule A on unseen cases", labelpad=10)
        ax.tick_params(length=0, pad=6)
        ax.spines[:].set_visible(False)
    axes[0].set_yticks(range(len(names)), names)
    axes[0].invert_yaxis()
    fig.text(.035, .932, "Which rule wins when both fit the training set?", weight="bold", fontsize=18)
    fig.text(.035, .874, "Means over 16 matched initializations per setting. Each pair starts with identical predictions.", fontsize=11)
    fig.text(.035, .772, "Rule A vs B     B scale", weight="bold")
    fig.text(.205, .816, "○  Hidden scale ⅛", color=left, fontsize=11, weight="bold")
    fig.text(.438, .816, "◆  Hidden scale 8", color=right, fontsize=11, weight="bold")
    fig.text(.035, .043, "B scale multiplies the inputs to rule B. Hidden scale changes the network’s parameterization. Overlapping symbols indicate equal means.")
    fig.savefig(folder / "scale.png", dpi=170)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("results"))
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.out.mkdir(parents=True, exist_ok=True)
    specs = [dict(index=i, a=a, b=b, scale=s) for i, a, b, s in PANEL]
    with ProcessPoolExecutor(args.jobs, initializer=deterministic) as pool:
        pairs = list(pool.map(run, specs))
        fixed = summarize(pairs)
        print("Fixed AdamW", {k: v for k, v in fixed.items() if k != "cells"}, flush=True)
        compensated = list(pool.map(run_compensated, pairs))
        adjusted = summarize_compensated(compensated)
        print("Adjusted AdamW", adjusted)
    for name, cells, summary in (("pairs", pairs, fixed),
                                 ("compensation", compensated, adjusted)):
        path = args.out / (name + ".json")
        path.write_text(json.dumps(dict(cells=cells, summary=summary),
                                   indent=2, sort_keys=True, allow_nan=False) + "\n")
    draw(args.out)


if __name__ == "__main__":
    main()
