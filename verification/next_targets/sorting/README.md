# Rescaling that changes nothing at the start chooses which sorting algorithm a transformer learns

**All seven planned claims and the control passed.** Rescaling one layer's attention weights by 2.5, with the starting function unchanged, moves the share of networks on
the two-stage algorithm from 42% to 8% (layer 1) or 80% (layer 2). Compensating the optimizer exactly brings back the baseline's choice in 127 of 128 networks.

The [plan](PLAN.md) and scripts were [public on GitHub](https://github.com/HalvorLande/two-laws-program/commit/5bd57c7082e1fcfdc74986ae25a129280aa23456) before any test network was trained, 27 December 2026.
Task and the two algorithms are from Gatmiry et al. (arXiv 2610.26974), the compensation rule from Kim (arXiv 2610.18085).

| | Claim | Result (95% interval) | Verdict |
|---|---|---|---|
| 1, primary | Layer 2 rescaled minus layer 1 rescaled, two-stage share, 64 seeds | .72 [.61, .83] | pass |
| 2 | Each side moves from the baseline | −.34 [−.47, −.23] and +.38 [.25, .50] | pass |
| 3 | Compensation removes it | 0 and 1 of 64 seeds change type | pass |
| 4 | Rescaling both layers roughly cancels | share .33 against .42, −.09 [−.22, .03] | pass |
| 5 | The type at update 400 lasts to 4,000 | 72 of 72 networks | pass |
| 6 | It holds with 256 values | .38 [.22, .53], 32 seeds | pass |
| 7 | The types differ on lists four times longer | 95.0% against 87.9% of tokens, +.07 [.06, .08] | pass |
| Control | Starting layer 2 1.3 times larger, as published | +.34 [.23, .47] | pass |

**At c = 1.5** (no threshold set): layer 2 minus layer 1 is .27 [.16, .38]. The effect is smaller but does not need an extreme start.

## Further checks (exploratory, [`extra.txt`](extra.txt))

- **Same start, opposite algorithm.** 46 of 64 seeds end on different algorithms depending on which layer was rescaled.
- **Changes go one way.** Rescaling layer 1 moved 22 seeds to one-stage and none back. Layer 2 moved 25 to two-stage and 1 back.
- **The cut-off does not matter much.** Moving it from .5 to anything between .2 and .8 keeps the primary difference between .66 and .73.
- **Rescaling changes performance directly.** On lists of 64, the layer 2 arm beats the layer 1 arm by 4.7 points [3.0, 6.4], although both sort lists of the training length about 99% correctly.
- **Separate code** (`recheck.py`: plain PyTorch, `torch.optim`, CPU, 24 new seeds and data): 9, 2 and 15 of 24 for baseline, layer 1 and layer 2. Difference .54 [.33, .75].

## What happened during the run

`confirm.py` finished part A and then ran out of GPU memory in part B. B was restarted from the beginning, and C run, through [`resume.py`](resume.py), which only clears unused GPU buffers.
The frozen files did not change, and none of the test's results were opened before all parts were done. The separate check below had been read by then. Nothing from the interrupted attempt was saved. Two unwrapped runs differ from each other as much as from a wrapped one.

## Limits

- **The configuration was chosen because both algorithms occur there.** In the pilot, widths 48 and 64 gave only one-stage networks at 128 values, so there was nothing to choose between.
- **Smaller than published:** width 32, batch 256, 4,000 updates, against batch 4,096 and 60,000 updates. The paper does not state several details. Its other control, layer 1 started 1.2 times larger, did not
  reproduce in our pilot (3 of 8, where it reports none).
- **The mechanism is not shown.** The results fit the idea that the rescaled layer gets a head start, but the plan does not test that against other accounts.
- **"Both layers"** passed its threshold, but 16 of 64 seeds changed type. The shares are close, not the individual networks.
- c = 2.5 matches the largest query–key imbalance Kim reports in Pythia 410M. Most public models in that survey are closer to balance.
- One task, one optimizer family. On the GPU runs repeat only up to rounding. This says nothing about physics or the wider program.

## Commands

From this folder. Parts A, B and C take about 9, 12 and 4 minutes on an M4 Pro. Move the JSON files away first.

```sh
python3 check.py                 # exactness, float64
for p in A B C; do python3 resume.py $p; done
python3 confirm.py score
python3 extra.py
python3 recheck.py 24            # five minutes on three CPU processes
```
