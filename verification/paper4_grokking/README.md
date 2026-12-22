# Paper 4 · grokking pilot

[Read the findings](DERIVATION.md) · [Pilot design](protocol.md) · [Proposal v1.1 on GitHub](https://github.com/HalvorLande/two-laws-program/blob/323d86c09d2d50bd405552d321627506d047bb45/research_proposal_liam_grokking.tex)

[Follow-up on rule choice, rescaling and neuron removal](selection/README.md)

[Can a change of coordinates reverse which event comes first?](invariance/README.md)

[Fresh test of output rank as a forecast of generalization](functional/README.md)

[Matched replication against diagnostic loss](replication/README.md)

[Does output rank give an earlier warning? Four deadlines on fresh runs](horizons/README.md)

## Check the saved result

Run from this directory with Python 3.10 or later. The score replay only needs NumPy and SciPy. The smoke suite also checks PyTorch training, split integrity, synthetic controls, event timing, censoring and independent re-fitting of every forecast without evaluation outcomes.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python -m src.pipeline replay results
python smoke.py
```

From the repository root, `python verify_all.py --grokking` includes these checks alongside the existing Python suites.

## Train from scratch

Use a fresh checkout or an empty run directory. Use local disk for checkpoints. The runner refuses to overwrite existing training folders or a frozen forecast. The 4 denotes concurrent processes, each using one PyTorch CPU thread.

```sh
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python -m src.train dev 4
python -m src.train test 4
python -m src.pipeline freeze replay
python -m src.pipeline score replay
python -m src.pipeline replay replay
python -m src.switch replay --jobs 3
python -m src.controls replay
python -m src.figures replay
```

The design uses [the base configuration](configs/pilot.json) with [amendment 1](configs/pilot-amendment-1.json). [The paired pilot](configs/paired-pilot.json) branches only from development checkpoints. No command above launches a confirmatory sweep. The default run folders hold model states every 100 updates, optimizer state and sampling RNG every 1,000 updates, the actual split, a manifest and diagnostic measurements. The portable results directory includes the complete feature traces, frozen coefficients, predictions and outcome accuracies. Replaying the Brier score needs no model checkpoints.

If the checkout is cloud-synced, a symlink to an empty local directory named `runs` can keep the large training checkpoints out of sync. Numerical results can differ slightly across platforms. Tested on Apple silicon, Python 3.13.1, NumPy 2.2.2, SciPy 1.16.0, PyTorch 2.7.1 and Matplotlib 3.10.0.
