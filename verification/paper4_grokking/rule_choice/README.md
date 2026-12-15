# Which rule wins when both fit?

Run these commands from this directory. Both programs use the CPU and generate all 256 inputs locally. The reference run used Python 3.13.1, PyTorch 2.7.1 and Matplotlib 3.10.0.

```sh
python3 -m pip install torch==2.7.1 matplotlib==3.10.0
python3 witness.py
python3 sweep.py --jobs 4 --out results
```

The witness needs only PyTorch. For seed 12096, all six runs fit 128/128 training examples. At hidden scales ⅛, 1 and 8, the counts following A on the other 128 examples were **128, 128, 0** with fixed AdamW and **128, 128, 128** with adjusted AdamW. The witness checks the initial and final equalities. The sweep also compares the intervening training logits.

![Mean share of unseen cases following A at two hidden scales, before and after adjusting AdamW](scale.png)

## Reading the figure

Each input consists of eight signs. A is the product of the first a signs and B the product of the next b signs. After computing the rules we multiply the b inputs by the multiplier printed on the left. A and B agree on all 128 training cases and disagree on the remaining 128. The horizontal axis measures agreement with A on those remaining cases. Neither rule is privileged as the ground truth.

Within each row we clone the same 8–64–1 ReLU network at three hidden scales c. Incoming weights and biases scale by c, outgoing weights by 1/c and the output bias stays fixed. All 256 initial logits must match exactly. Each clone gets 800 full-batch AdamW updates with binary cross-entropy on logits. The figure shows the two extremes. The unit-scale clone is the reference.

For a parameter block multiplied by s, its gradient scales by 1/s. With fresh optimizer state the first and second moments then scale by 1/s and 1/s². Dividing epsilon by s preserves the normalized gradient. Multiplying the learning rate by s scales the update accordingly, and dividing weight decay by s keeps the shrinkage factor fixed. This argument applies to the positive rescalings tested here. Changing the inputs to B is a separate intervention.

## Checking the sweep

The ten rows are a fixed exploratory panel. An earlier screen of 49 settings retained all ten where separate fits to each rule succeeded and forecasts based on weight norm and weighted effective rank disagreed, including ties against a preference. The script embeds these settings and their original IDs. It uses 16 fresh seeds per row starting at 10000 + 16 × ID. Counts describe this selected panel.

- `results/pairs.json` records all 480 fixed-setting fits. All fit the training set perfectly. In 27 of 160 pairs each extreme followed a different rule on at least 90% of unseen cases. In 22 of those pairs each followed its rule on every unseen case. Four rows had a mean A-share gap of at least 25 percentage points.
- `results/compensation.json` compares each adjusted extreme with unit scale before each of 800 updates on the training set and once on all inputs after training. All 256,320 vector comparisons matched exactly on the reference CPU. Other hardware or software versions may differ.
- `results/scale.png` is regenerated from both files. In the adjusted panel B accounts for 1,854/2,048 predictions at 1 vs 4 (×5) and 1,865/2,048 at 2 vs 4 (×3). Each denominator counts 16 seeds × 128 unseen inputs at a single hidden scale.

For a concrete description cost, encode each selected index as a 1 followed by three index bits, in ascending order, then end the list with 0. This prefix code costs 4k + 1 bits for k inputs. The shorter description can lose. The sweep measures final rule choice under ambiguity. Estimating the work needed to reach a rule would require a stopping criterion and measurements along the way. The modular-addition grokking forecast remains a separate experiment.
