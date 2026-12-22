"""Paired changes in forecast error by held-out setting."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator

from src.pipeline import read
from src.study import CFG
from .design import TEST


def draw(folder):
    s = read(folder/"summary.json")
    ink, muted, good, bad = "#132f46", "#486175", "#007469", "#ae441e"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "text.color": ink, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": ink})
    fig, ax = plt.subplots(figsize=(11, 7.5))
    fig.subplots_adjust(left=.365, right=.86, top=.738, bottom=.18)
    labels = []
    delta = s["delta"]
    lo, hi = s["interval"]
    gain = {k: v["joint"]-v["functional"] for k, v in s["cells"].items()}
    span = max(hi, .005, *gain.values())-min(0, lo, *gain.values())
    ax.set_xlim(min(0, lo, *gain.values())-.09*span, max(hi, .005, *gain.values())+.09*span)
    ax.set_ylim(len(TEST)+.9, -.6)
    ax.axvline(0, color=ink, lw=1)
    ax.axvline(CFG["delta"], color=muted, ls="--", lw=1)
    ax.set_axisbelow(True)
    ax.grid(axis="x", color="#e4ebef")
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=9)
    ax.xaxis.set_major_locator(MaxNLocator(nbins=6))
    for i, (arch, width, fraction, decay) in enumerate(TEST):
        key = f"T{i+1:02d}"
        name = "MLP" if arch == "mlp" else "Transformer"
        labels.append(f"{key}     {name} {width}     {fraction:.0%}     {decay:.2f}")
        if key in gain:
            diff = gain[key]
            color = good if diff >= 0 else bad
            ax.hlines(i, 0, diff, color=color, lw=2)
            ax.scatter(diff, i, color=color, s=45, zorder=3)
            text = f"{diff:+.5f}" if abs(diff) >= 5e-6 else "≈ 0"
        else:
            text, color = "Unscored", muted
        ax.text(1.03, i, text, transform=ax.get_yaxis_transform(), color=color, va="center")
    ax.axhline(5.5, color="#bccad3", lw=.9)
    ax.axhline(len(TEST)-.45, color="#bccad3", lw=.9)
    y = len(TEST)+.3
    ax.hlines(y, lo, hi, color=ink, lw=2.7)
    ax.scatter(delta, y, marker="D", s=58, color=ink, zorder=4)
    ax.text(1.03, y, f"{delta:+.5f}", transform=ax.get_yaxis_transform(), weight="bold", va="center")
    ax.set_yticks([*range(len(TEST)), y], labels+["Mean and 95% interval"])
    ax.set_xlabel("Brier loss reduction from adding the change in output rank", labelpad=11)
    fig.text(.041,.923,"Does output rank improve grokking forecasts?", fontsize=20, weight="bold")
    fig.text(.042,.87, f"{s['scored_runs']} scored runs across {len(gain)} held-out settings. Each setting receives equal weight.", fontsize=12)
    fig.text(.042,.79,"Setting     Model width     Train     Decay", weight="bold")
    fig.text(.365,.79,"Reduction in forecast error", color=ink, weight="bold")
    fig.text(.884,.79,"Change", color=ink, weight="bold")
    fig.text(.042,.048,"The dashed line marks the 0.005 benchmark. The interval resamples settings and whole runs within settings.", color=muted)
    fig.savefig(folder/"forecast.png", dpi=155)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    draw(parser.parse_args().folder)
