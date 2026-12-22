"""Plot paired forecast gains across the fresh panel."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
from matplotlib.lines import Line2D

from src.pipeline import read
from .design import GRID, ARCH


def draw(folder):
    s = read(folder/"summary.json")
    ink, grey, grid = "#172f48", "#516378", "#dbe3ec"
    colors = dict(mlp="#077c76", transformer="#ae4f1a", pooled=ink)
    markers = dict(mlp="o", transformer="D", pooled="s")
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.labelcolor": ink, "text.color": ink,
                         "xtick.color": grey, "ytick.color": ink})
    fig = plt.figure(figsize=(11, 8.2))
    ax = fig.add_axes([.37,.161,.585,.575])
    fig.text(.04,.937,"Does output rank add to the forecast from loss?", fontsize=20, weight="bold")
    fig.text(.04,.888,f"{s['pairs']} matched pairs across {len(s['matched'])} settings. Positive values mean lower error after adding rank.", fontsize=12)
    labels = {"mlp":"MLP", "transformer":"Transformer", "pooled":"Mean of both"}
    legend = [Line2D([], [], color=c, marker=markers[k], ms=8, lw=0, label=labels[k])
              for k,c in colors.items()]
    fig.legend(handles=legend, loc="center left", bbox_to_anchor=(.025,.833), frameon=False,
               fontsize=11, ncol=3, handletextpad=.25)
    fig.text(.04,.767,"Setting     Width      Train       Decay      Pairs", weight="bold")
    fig.text(.37,.767,"Brier loss reduction", weight="bold")
    rows = []
    for i, (width, frac, decay) in enumerate(GRID):
        key = f"S{i+1:02d}"
        row = s["matched"].get(key)
        count = row["pairs"] if row else 0
        rows.append(f"{key}      {width}     {frac:5.1%}     {decay:.2f}      {count}")
        if i%2 == 0:
            ax.axhspan(i-.47, i+.47, color="#f4f7f9", zorder=-3)
        if row is None:
            ax.text(.5, i, "No complete pairs", transform=ax.get_yaxis_transform(), color=grey)
            continue
        gains = [row[k]["gain"] for k in ARCH]
        ax.hlines(i, min(gains), max(gains), color="#b1bfce", lw=2, zorder=1)
        for a, x in zip(ARCH, gains):
            ax.scatter(x, i, s=68 if a=="mlp" else 28, marker=markers[a], zorder=3,
                       edgecolors=colors[a], facecolors="white" if a=="mlp" else colors[a], lw=1.7)
    n = len(GRID)
    ax.axhline(n-.38, color=grid)
    locations = list(range(n))
    for j, key in enumerate(colors):
        y = n+.32+j
        value = s["overall"][key]["gain"]
        locations.append(y)
        rows.append(f"{labels[key]}    {value:+.4f}")
        lo, hi = s["intervals"][key]
        ax.hlines(y, lo, hi, color=colors[key], lw=2.4)
        ax.scatter(value, y, marker=markers[key], s=60, color=colors[key], zorder=3)
    ax.axvline(0, color=ink, lw=1.2)
    ax.set_ylim(n+3.1,-.6)
    ax.set_yticks(locations, rows, fontfamily="DejaVu Sans Mono", fontsize=9.5)
    ax.set_axisbelow(True)
    ax.xaxis.set_major_locator(MaxNLocator(nbins=7))
    ax.margins(x=.06)
    ax.spines[:].set_visible(False)
    ax.grid(axis="x", color=grid, lw=.7)
    ax.tick_params(length=0, pad=8)
    fig.text(.04,.066, "Each pair shares the same data split and training batches. Each setting has equal weight in the mean.", fontsize=10, color=grey)
    fig.text(.04,.036, "The bottom rows show means and paired 95% intervals from resampling settings and seeds.", fontsize=10, color=grey)
    fig.savefig(folder/"matched.png", dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    draw(parser.parse_args().folder)
