"""Plot timing relative to generalization for runs with both onsets observed."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from matplotlib.lines import Line2D

from src.pipeline import read, unpack
from src.study import ROOT, CFG
from .report import rank

HERE = ROOT / "invariance"
INK, TEAL, ORANGE, GREY = "#142e49", "#00766e", "#b94317", "#53687c"


def draw():
    dates = read(HERE/"summary.json")["timing"]
    pilot = read(ROOT/"results/summary.json")["timing"]
    pairs = []
    for key, row in dates.items():
        event = pilot[key]["event"]
        if row and event and all(row.values()):
            pairs.append((row["raw"]-event, row["rescaled"]-event, key))
    pairs.sort(key=lambda t: (t[1], t[0]))
    before_after = sum(a*b < 0 for a, b, _ in pairs)
    chosen = max(pairs, key=lambda t: abs(t[0]-t[1]))[2]
    times = pilot[chosen]
    trace = [r for r in unpack(HERE/"ranks.json.gz")[chosen] if r["step"] >= times["fit"]]
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "text.color": INK, "axes.labelcolor": INK,
                         "xtick.color": GREY, "ytick.color": GREY})
    fig, (left, right) = plt.subplots(1, 2, figsize=(12.5, 7.3), width_ratios=[1.18, 1])
    fig.subplots_adjust(left=.073, right=.963, top=.736, bottom=.192, wspace=.30)
    fig.text(.036, .928, "When does compression happen?", weight="bold", fontsize=21)
    fig.text(.036, .873, "Rescaling hidden units preserves every output score but can change which event appears to happen first.", fontsize=12)
    handles = [Line2D([], [], color=c, marker=m, lw=2, label=l)
               for c, m, l in [(TEAL, "o", "Original"), (ORANGE, "D", "Rescaled")]]
    fig.legend(handles=handles, loc="center left", bbox_to_anchor=(.028,.814),
               frameon=False, ncol=2, fontsize=11)
    for ax in (left, right):
        ax.spines[:].set_visible(False)
        ax.tick_params(length=0, pad=6)
        ax.set_axisbelow(True)
    left.set_title(f"{chosen}   /   Largest observed shift", loc="left", weight="bold", pad=12)
    left.axhline(1-CFG["drop"], color=GREY, ls="--", lw=1)
    left.axvline(times["event"], color=INK, ls=":", lw=1.4)
    left.text(times["event"], 1.014, f"Generalization at {times['event']:,}", ha="center", fontsize=9)
    left.text(3150,.89,"10% drop", va="top", fontsize=9, color=GREY)
    for metric, color, marker, offset in (("raw", TEAL, "o", (-29,-17)),
                                          ("rescaled", ORANGE, "D", (0,15))):
        steps = [r["step"] for r in trace]
        values = [rank(r, metric)/rank(trace[0], metric) for r in trace]
        t = dates[chosen][metric]
        y = values[steps.index(t)]
        left.plot(steps, values, color=color, lw=2.5)
        left.scatter(t, y, color=color, s=60, marker=marker, zorder=3)
        left.annotate(f"{t:,}", (t,y), xytext=offset, textcoords="offset points",
                      color=color, weight="bold", ha="center", fontsize=11)
    left.set_ylim(.635, 1.04)
    left.set_xlim(times["fit"]-50, CFG["steps"]+60)
    left.set_xticks([1300, 2000, 3000, 4000, 5000])
    left.set_yticks([.7,.8,.9,1.])
    left.yaxis.set_major_formatter(PercentFormatter(1, decimals=0))
    left.set_ylabel("Effective rank relative to training fit", labelpad=8)
    left.set_xlabel("Training update", labelpad=10)
    right.set_title(f"Event order reverses in {before_after} of {len(pairs)} comparable runs",
                    loc="left", weight="bold", pad=12)
    right.axvline(0, ls=":", color=INK, lw=1.4)
    for i, (a,b,name) in enumerate(pairs):
        if a*b < 0:
            right.axhspan(i-.46, i+.46, color="#fcf0e8", zorder=-2)
        right.plot([a,b], [i,i], color="#8c9eaa", lw=1.7)
        right.scatter(a, i, s=42, facecolor="white", edgecolor=TEAL, lw=1.7, zorder=2)
        right.scatter(b, i, s=16, color=ORANGE, marker="D", zorder=3)
    right.set_yticks(range(len(pairs)), [t[2] for t in pairs], fontsize=8.5)
    right.set_ylim(-.65, len(pairs)-.35)
    right.set_xticks([-1000, -500, 0, 500, 1000, 1500, 2000])
    right.set_xlabel("Updates before (−) or after (+) generalization", labelpad=10)
    fig.text(.036,.065, "Onset requires three consecutive checkpoints at or beyond the threshold (10% rank drop or 90% held-out accuracy).", fontsize=10, color=GREY)
    fig.text(.036,.034, "The right panel includes runs with all three onsets observed. Shaded rows mark a reversal. The full pilot contains 70 runs.", fontsize=10, color=GREY)
    fig.savefig(HERE/"timing.png", dpi=170)
    plt.close(fig)


if __name__ == "__main__":
    draw()
