"""Illustrate the forecast horizon and the separate continuation."""
from pathlib import Path
import argparse
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from src.pipeline import read


def draw(folder):
    case = read(folder/"followup.json")
    history = read(folder/"outcomes.json")[case["run"]]
    ink, grey, blue, orange = "#172f48", "#526778", "#086c76", "#ae4f1a"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.labelcolor": ink, "text.color": ink,
                         "xtick.color": grey, "ytick.color": grey})
    fig, ax = plt.subplots(figsize=(10, 5.6))
    fig.subplots_adjust(left=.095, right=.96, top=.723, bottom=.215)
    fig.text(.042,.91,"A forecast that arrived too early", fontsize=19, weight="bold")
    fig.text(.042,.838,"At update 4,000, the chance of confirmed generalization by 5,000 was estimated at", fontsize=11)
    fig.text(.042,.786,"9% from diagnostic loss alone    /    69% with output rank", color=ink, fontsize=12, weight="bold")
    ax.set(xlim=(3400, 8000), ylim=(-.035,1.09))
    ax.axvspan(4000, 5000, color="#e0f2ee")
    ax.axhline(.90, color=grey, ls=":", lw=1)
    ax.axvline(5000, color=ink, lw=1.15, ls="--")
    ax.text(4500,.74,"Forecast\nwindow", ha="center", color=blue, weight="bold")
    ax.text(6840,.66,"Exploratory extension", color=orange, ha="center", weight="bold")
    for t,color in ((history,blue), (history[-1:]+case["extra"],orange)):
        ax.plot([p["step"] for p in t], [p["accuracy"] for p in t], lw=2.7, color=color)
    ax.scatter(5000, history[-1]["accuracy"], c=blue, s=58, zorder=5)
    ax.annotate(f'{history[-1]["accuracy"]:.1%} at the deadline', (5000,history[-1]["accuracy"]),
                xytext=(-9,20),textcoords="offset points", color=blue, ha="right", weight="bold")
    t = case["confirmed"]
    y = next(p["accuracy"] for p in case["extra"] if p["step"] == t)
    ax.scatter(t, y, c=orange, s=58, zorder=5)
    ax.annotate(f'Confirmed at {t:,}', (t,y), xytext=(16,-34),textcoords="offset points",
                arrowprops=dict(arrowstyle="-",color=orange), color=orange, weight="bold")
    ax.set_yticks([0,.25,.5,.75,.90,1.])
    ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    ax.set_xticks([3500,4000,4500,5000,5500,6000,6500,7000,7500,8000])
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, pad=6)
    ax.set_xlabel("Training update", labelpad=7)
    ax.set_ylabel("Held-out accuracy", labelpad=9)
    fig.text(.042,.044,"One selected transformer (S05, seed 93044). Confirmation requires three consecutive checkpoints at 90% or higher.", color=grey, fontsize=9)
    fig.savefig(folder/"case.png",dpi=165)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    draw(parser.parse_args().folder)
