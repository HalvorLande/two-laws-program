"""Regenerate pilot figures and calibration table from the portable receipts."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import numpy as np

from .forecast import label
from .pipeline import read, unpack
from .study import CFG, ROOT, save

NAVY, TEAL, RUST, GREY = "#163653", "#007A70", "#BE4D28", "#738494"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.spines.left": False,
                     "axes.edgecolor": "#c8d2d9", "text.color": NAVY,
                     "axes.labelcolor": NAVY, "xtick.color": NAVY, "ytick.color": NAVY,
                     "axes.titleweight": "bold", "axes.titlecolor": NAVY,
                     "axes.grid": True, "axes.grid.axis": "y", "grid.color": "#e5ebee",
                     "axes.axisbelow": True, "xtick.major.size": 0, "ytick.major.size": 0})


def percent(ax):
    ax.set_ylim(-.04, 1.04)
    ax.set_yticks([0, .5, 1])
    ax.yaxis.set_major_formatter(PercentFormatter(1, decimals=0))


def traces(dest):
    diagnostics = unpack(dest / "features.json.gz")
    pred = read(dest / "predictions.json")
    test = read(dest / "test.json")
    fig, axes = plt.subplots(3, 2, figsize=(11, 7), sharex=True, layout="constrained")
    for i, name in enumerate(CFG["illustrations"]):
        acc, rank, forecast = axes[:, i]
        rows = diagnostics[name]
        steps = [r["step"] for r in rows]
        arch = "MLP" if i == 0 else "Transformer"
        acc.set_title(f"{arch}  /  {name}", loc="left", pad=12)
        for key, color, title in [("train_acc", GREY, "Train"), ("native", TEAL, "Native"),
                                  ("probe", RUST, "Probe")]:
            acc.plot(steps, [r[key] for r in rows], color=color, label=title, lw=1.9)
        acc.plot(steps, [r["accuracy"] for r in test[name]], color=NAVY,
                 linestyle="--", label="Outcome", lw=1.3)
        acc.legend(ncol=4, fontsize=8, loc="lower left", bbox_to_anchor=(0, 1.12),
                   borderaxespad=0, frameon=False)
        percent(acc)
        rank.plot(steps, [r["rank"] for r in rows], color=NAVY, lw=2)
        if pred[name]:
            for key, c, title in [("joint", GREY, "Joint"), ("compression", TEAL, "Joint + compression")]:
                forecast.plot([r["step"] for r in pred[name]], [r[key] for r in pred[name]],
                              label=title, color=c, lw=2)
            forecast.legend(loc="lower right", frameon=False, fontsize=9)
        else:
            forecast.text(.5, .5, "No forecast issued\nTraining accuracy never sustained 99%",
                          transform=forecast.transAxes, ha="center", va="center",
                          bbox=dict(facecolor="white", edgecolor="none"))
        percent(forecast)
        forecast.set_xlabel("Optimizer updates")
        forecast.set_xlim(0, CFG["steps"])
    for ax, title in zip(axes[:, 0], ["Accuracy", "Effective rank", "Forecast probability"]):
        ax.set_ylabel(title)
    fig.savefig(dest / "traces.png", dpi=170, bbox_inches="tight")
    plt.close(fig)


def interventions(dest):
    pairs = read(dest / "switch.json")["pairs"]
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 3.9))
    fig.subplots_adjust(left=.08, right=.98, bottom=.21, top=.79, wspace=.26)
    for ax, metric in zip(axes, ["accuracy", "rank"]):
        ax.set_title("Unseen sums" if metric == "accuracy" else "Effective rank on diagnostic inputs",
                     loc="left", pad=10)
        for branch, color, title in [("control", RUST, "Decay stays off"), ("switched", TEAL, "Decay turns on")]:
            rows = [v[branch]["trace"] for k, v in pairs.items() if k.startswith("B")]
            t = [x["step"] for x in rows[0]]
            y = np.array([[x[metric] for x in r] for r in rows])
            ax.fill_between(t, y.min(0), y.max(0), color=color, alpha=.16, lw=0)
            ax.plot(t, y.mean(0), color=color, label=title, lw=2.5)
        ax.set_xlim(t[0], t[-1])
        ax.set_xticks(t[::10])
        ax.set_xlabel("Optimizer updates")
    percent(axes[0])
    axes[0].legend(loc="center right", frameon=False, fontsize=9)
    fig.text(.08, .94, "Five matched MLP pairs starting at update 1,000", fontsize=15, weight="bold")
    fig.text(.08, .025, "Lines show the mean. Shading spans all five seeds. Each pair shares its starting weights, optimizer state and batches.", fontsize=9)
    fig.savefig(dest / "switch.png", dpi=170, bbox_inches="tight")
    plt.close(fig)


def calibration(dest):
    timing = read(dest / "summary.json")["timing"]
    predictions = read(dest / "predictions.json")
    bins = {}
    for m in ["joint", "compression"]:
        bins[m] = []
        for n in range(5):
            rows = [(r[m], label(r["step"], timing[k]["event"]))
                    for k, v in predictions.items() for r in v if min(4, int(5*r[m])) == n]
            valid = [(p, y) for p, y in rows if y is not None]
            if valid:
                p, y = zip(*valid)
                bins[m].append(dict(left=n/5, count=len(y), predicted=sum(p)/len(p),
                                    observed=sum(y)/len(y)))
    save(dest / "calibration.json", bins)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, nargs="?", default=ROOT / "replay")
    dest = parser.parse_args().destination
    traces(dest)
    interventions(dest)
    calibration(dest)
