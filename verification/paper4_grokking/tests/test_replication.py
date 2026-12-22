import unittest
from collections import defaultdict
from statistics import mean

import torch

from functional.pipeline import sha
from replication.design import ARCH, GRID, check_design, panel
from replication.forecast import KEYS, predict, recover
from replication.pipeline import replay
from replication.score import bootstrap, run_scores
from src.data import split
from src.pipeline import read, unpack
from src.study import CFG, ROOT
from src.train import setup

DEST = ROOT/"replication/results"


class FreshForecast(unittest.TestCase):
    def test_design(self):
        check_design()
        groups = defaultdict(list)
        for r in panel():
            groups[r["seed"]].append(r)
        self.assertEqual(len(groups), len(GRID)*5)
        for specs in groups.values():
            self.assertEqual(tuple(r["arch"] for r in specs), ARCH)
            for k in ("width", "alpha", "decay", "seed", "cell"):
                self.assertEqual(specs[0][k], specs[1][k])
        self.assertEqual(KEYS["plus_rank"], KEYS["loss"] + ("C_functional",))

    def test_pairing(self):
        with torch.random.fork_rng():
            for a, b in [list(panel())[0:2], list(panel())[-2:]]:
                batches = []
                for run in (a, b):
                    train = split(run["seed"], run["alpha"])["train"]
                    _, _, rng = setup(run, CFG)
                    batches.append(train[torch.randint(len(train), (1024,), generator=rng)])
                self.assertTrue(torch.equal(*batches))

    def test_bootstrap_respects_pairing(self):
        result = bootstrap([[[.2, .3], [-.2, -.1]], [[-.1, 0]]])
        for v in result["contrast"]:
            self.assertAlmostEqual(v, .1, places=14)
        self.assertLess(result["pooled"][0], result["pooled"][1])

    def test_window_decisions(self):
        row = lambda t, a, b: dict(step=t, loss=a, plus_rank=b)
        trace = [dict(step=step, train_acc=1.) for step in range(0, 1200, 100)]
        rows = [row(500, .3, .5), row(600, .9, .1), row(1500, .1, .8)]
        out = run_scores(rows, trace, 1500)
        self.assertEqual((out["n"], out["positive"], out["loss_wins"], out["plus_rank_wins"]),
                         (2, 2, 1, 1))
        self.assertEqual(run_scores([row(4100, .9, .2)], trace, None)["n"], 0)

    def test_refit_frozen_probabilities(self):
        models = recover()
        traces = unpack(DEST/"features.gz")
        saved = unpack(DEST/"predictions.gz")
        for spec in panel():
            k = spec["run"]
            rows = predict(models, spec, traces[k])
            self.assertEqual([r["step"] for r in rows], [r["step"] for r in saved[k]])
            for a, b in zip(rows, saved[k]):
                for tag in KEYS:
                    self.assertAlmostEqual(a[tag], b[tag], delta=1e-5)

    def test_replay_and_pair_weights(self):
        for name, expected in read(DEST/"scores.json").items():
            self.assertEqual(sha(DEST/name), expected)
        s = replay(DEST)
        self.assertEqual(s, read(DEST/"summary.json"))
        # Independently score each pair from probabilities and accuracy traces.
        probs = unpack(DEST/"predictions.gz")
        outcomes = read(DEST/"outcomes.json")
        groups = defaultdict(lambda: defaultdict(list))
        for spec in panel():
            key = spec["run"]
            rows = outcomes[key]
            t = next((rows[i]["step"] for i in range(2, len(rows))
                      if min(r["accuracy"] for r in rows[i-2:i+1]) >= .9), float("inf"))
            diffs = []
            for p in probs[key]:
                if p["step"] >= t or p["step"] > 4000:
                    continue
                y = int(t <= p["step"]+1000)
                diffs.append((p["loss"]-y)**2 - (p["plus_rank"]-y)**2)
            if diffs:
                groups[spec["cell"]][spec["seed"]].append(mean(diffs))
        effects = [[mean(v) for v in d.values() if len(v) == 2] for d in groups.values()]
        self.assertEqual(s["pairs"], sum(map(len, effects)))
        self.assertAlmostEqual(s["overall"]["pooled"]["gain"], mean(mean(v) for v in effects if v))

    def test_prior_posthoc_setting_scores(self):
        # Check reconstruction of both original forecasters on every former cell.
        from functional.design import runs
        from replication.forecast import PREVIOUS
        from src.forecast import label
        from src.pipeline import event_times
        events = event_times(read(PREVIOUS/"test.json"))
        traces = unpack(PREVIOUS/"features.gz")
        models = recover()
        scores = defaultdict(list)
        for spec in runs("test"):
            key = spec["run"]
            rows = predict(models, spec, traces[key])
            valid = [(r, label(r["step"], events[key])) for r in rows]
            losses = [[(r[k]-y)**2 for k in KEYS] for r, y in valid if y is not None]
            if losses:
                scores[spec["cell"]].append([mean(v) for v in zip(*losses)])
        prior = read(PREVIOUS/"posthoc.json")["cells"]
        self.assertEqual(set(prior), set(scores))
        for k, rows in scores.items():
            for col, expected in zip(zip(*rows), prior[k], strict=True):
                self.assertAlmostEqual(mean(col), expected, delta=1e-6)

    def test_separate_continuation(self):
        from src.forecast import onset
        f = read(DEST/"followup.json")
        trace = read(DEST/"outcomes.json")[f["run"]]
        self.assertEqual(trace[-1], f["original_end"])
        self.assertEqual([r["step"] for r in f["extra"]], list(range(5100, 8001, 100)))
        self.assertIsNone(onset(trace, "accuracy", .9))
        self.assertEqual(onset(trace + f["extra"], "accuracy", .9), f["confirmed"])
        self.assertEqual(f["forecast"], unpack(DEST/"predictions.gz")[f["run"]][0])
        self.assertGreater(f["confirmed"], f["forecast"]["step"]+CFG["horizon"])
