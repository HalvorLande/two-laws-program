"""Forecast quality and first-alert timing, from the scored packet."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import MaxNLocator

from src.pipeline import read
from src.study import CFG
from .design import HORIZONS
from .score import METRICS

INK, GREY, TEAL, RUST = "#162f47", "#4a6174", "#006f68", "#ae4d20"
GRID, WASH = "#dce5eb", "#eef4f6"
LABELS = [f"{h:,}" for h in HORIZONS]


def style(ax):
    ax.set_axisbelow(True)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=8)
    ax.grid(axis="x", color=GRID, lw=.7)
    ax.xaxis.set_major_locator(MaxNLocator(nbins=5))


def forecast_figure(folder, s):
    main = s["main"]
    fig = plt.figure(figsize=(12, 6.7))
    fig.text(.04,.916,"Does output rank help us see generalization coming?", fontsize=19, weight="bold")
    fig.text(.04,.854,f"{main['n']} networks   /   {len(main['cells'])} test settings   /   {s['windows']:,} common forecast windows at each horizon", fontsize=11, color=GREY)
    left = fig.add_axes([.113,.283,.299,.362])
    right = fig.add_axes([.623,.152,.33,.493])
    style(left)
    style(right)
    fig.text(.04,.753,"Forecast error", fontsize=13, weight="bold")
    fig.text(.493,.753,"How much did adding rank help?", fontsize=13, weight="bold")
    fig.text(.04,.697,"Steps ahead", fontsize=9, color=GREY)
    fig.text(.493,.697,"Steps ahead", fontsize=9, color=GREY)
    left.set_ylim(3.6, -.6)
    left.set_yticks(range(4), LABELS)
    left.set_xlabel("Brier loss   ·   lower is better", labelpad=9)
    for i, (a, b) in enumerate(zip(main["loss"], main["plus_rank"])):
        left.hlines(i, min(a,b), max(a,b), lw=2.3, color="#a1b5c1")
        left.scatter(a, i, s=100, facecolor="white", edgecolor=INK, lw=2, zorder=3)
        left.scatter(b, i, s=32, marker="D", color=TEAL, zorder=4)
    left.margins(x=.16)
    legend = [Line2D([], [], lw=0, marker="o", color=INK, markerfacecolor="white",
                     markeredgewidth=1.7, markersize=8, label="Diagnostic loss"),
              Line2D([], [], lw=0, marker="D", color=TEAL, markersize=6, label="Loss + output rank")]
    fig.legend(handles=legend, frameon=False, ncol=2, handletextpad=.25, columnspacing=1,
               loc="center left", bbox_to_anchor=(.047,.129), fontsize=10)
    right.axhspan(3.6, 5.6, color=WASH, zorder=-3)
    right.set_ylim(5.6,-.6)
    right.set_yticks(range(6), LABELS+["Long mean", "Long − short"])
    right.axvline(0, color=INK, lw=1.25)
    right.vlines(CFG["delta"], -.6, 4.5, color=GREY, ls="--", lw=1.15)
    for i,k in enumerate(METRICS):
        value = main["benefit"][k]
        lo, hi = s["intervals"][k]
        color = TEAL if value > 0 else RUST
        right.hlines(i, lo, hi, color=color, lw=2.)
        right.scatter(value, i, color=color, s=62, marker="o" if i<4 else "s", zorder=3)
    right.margins(x=.095)
    fig.text(.632,.697,"Higher error", fontsize=9, color=RUST)
    fig.text(.952,.697,"Lower error", fontsize=9, color=TEAL, ha="right")
    fig.text(.04,.025, "Bars show simultaneous 95% intervals for reductions in Brier loss. The dashed line marks the 0.005 benchmark.", fontsize=10, color=GREY)
    fig.savefig(folder/"horizons.png", dpi=165)
    plt.close(fig)


def alert_figure(folder, s):
    fig, axes = plt.subplots(1, 2, figsize=(11.5, 5.5))
    fig.subplots_adjust(left=.121,right=.942,top=.699,bottom=.282,wspace=.31)
    fig.text(.04,.905,"What happened at the first 50% alert?", fontsize=19, weight="bold")
    fig.text(.04,.837,"An alert counts as correct only if generalization follows within the stated horizon.", fontsize=11, color=GREY)
    top = max(s["alerts"][str(h)][key].get(status, 0) for h in HORIZONS
              for key in ("loss","plus_rank") for status in ("hit","false"))
    for j, (ax, status) in enumerate(zip(axes, ("hit", "false"))):
        style(ax)
        ax.set_title(["Correct first alerts", "Premature or false first alerts"][j],
                     loc="left", fontsize=12, weight="bold", pad=12)
        ax.set_ylim(3.6, -.6)
        ax.set_yticks(range(4), LABELS)
        ax.set_xlim(0, top*1.16+1)
        ax.xaxis.set_major_locator(MaxNLocator(nbins=5,integer=True))
        if not j:
            ax.set_ylabel("Steps ahead")
        ax.set_xlabel("Networks")
        for i,h in enumerate(HORIZONS):
            for offset,k,color in ((-.17,"loss",INK),(.17,"plus_rank",TEAL)):
                v = s["alerts"][str(h)][k].get(status,0)
                ax.barh(i+offset,v,.26, color=color)
                ax.text(v+top*.018, i+offset, str(v), va="center", fontsize=9)
    fig.text(.063,.077,"■  Diagnostic loss", color=INK, weight="bold")
    fig.text(.258,.077,"■  Loss + output rank", color=TEAL, weight="bold")
    fig.text(.535,.077,"Some networks never triggered an alert.", color=GREY)
    fig.savefig(folder/"alerts.png", dpi=155)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    folder = parser.parse_args().folder
    plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10,
                         "text.color":INK, "axes.labelcolor":INK,
                         "xtick.color":GREY, "ytick.color":INK})
    summary = read(folder/"summary.json")
    forecast_figure(folder, summary)
    alert_figure(folder, summary)
