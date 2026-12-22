"""Draw the matched scale comparison directly from the saved trial shares."""
import argparse
import json
from pathlib import Path
from statistics import mean

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter


def draw(folder):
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    draw(parser.parse_args().folder)
