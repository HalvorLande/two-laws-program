import unittest

import torch

from functional.design import RANKS, runs
from functional.forecast import MODELS, forecast, points
from functional.pipeline import replay, sha
from functional.score import interval
from functional.train import functional_rank
from src.pipeline import read, unpack
from src.study import ROOT, cells

DEST = ROOT/"functional"/"results"


class FunctionalRank(unittest.TestCase):
    def test_rank_identities(self):
        z = torch.tensor([[1., 0., -1.], [-1., 1., 0.], [0., -1., 1.]],
                         dtype=torch.double)
        self.assertAlmostEqual(functional_rank(z), 2.)
        self.assertAlmostEqual(functional_rank(z.log_softmax(1)), 2.)
        self.assertAlmostEqual(functional_rank(z + torch.arange(3.)[:, None]), 2.)
        self.assertAlmostEqual(functional_rank(z*4 + torch.arange(3.)), 2.)
        self.assertIsNone(functional_rank(torch.ones_like(z)))
        self.assertAlmostEqual(functional_rank(z[:2]), 1.)

    def test_mixing_and_permutation(self):
        with torch.random.fork_rng():
            torch.manual_seed(810)
            h = torch.randn(13, 7, dtype=torch.double)
            w = torch.randn(7, 11, dtype=torch.double)
            a = torch.randn(7, 7, dtype=torch.double) + 6*torch.eye(7)
            z = h@w
            self.assertAlmostEqual(functional_rank(z),
                                   functional_rank((h@a) @ torch.linalg.solve(a, w)), places=11)
            self.assertAlmostEqual(functional_rank(z), functional_rank(z.flip(0, 1)), places=11)

    def test_fresh_panel(self):
        folds = ("dev", "test")
        old = [s for f in folds for s in cells(f)]
        fresh = [s for f in folds for s in runs(f)]
        def key(s):
            return s["width"], s["alpha"], s["decay"]
        self.assertEqual(len(fresh), 100)
        self.assertEqual(len({s["seed"] for s in fresh}), 100)
        self.assertTrue({s["seed"] for s in fresh}.isdisjoint(s["seed"] for s in old))
        self.assertEqual(len({key(s) for s in fresh}), 20)
        self.assertTrue({key(s) for s in fresh}.isdisjoint(key(s) for s in old))
        self.assertEqual(MODELS["functional"], MODELS["joint"] + ("C_functional",))
        self.assertEqual(interval([[.25, .25], [.25]]), [.25, .25])

    def test_no_lookahead(self):
        trace = unpack(DEST/"features.gz")
        spec = next(runs("test"))
        rows = trace[spec["run"]]
        full = list(points(spec, rows))
        self.assertTrue(full)
        t = full[0]["step"]
        prefix = [r for r in rows if r["step"] <= t]
        self.assertEqual(list(points(spec, prefix)), full[:1])
        for name in RANKS:
            missing = prefix[:-1]+[dict(prefix[-1], **{name: None})]
            self.assertFalse(list(points(spec, missing)))

    def test_freeze_refit_and_score(self):
        traces = unpack(DEST/"features.gz")
        dev = read(DEST/"dev.json")
        self.assertEqual(set(dev), {s["run"] for s in runs("dev")})
        self.assertTrue(set(dev).isdisjoint(read(DEST/"test.json")))
        _, new = forecast(traces, dev)
        expected = unpack(DEST/"predictions.gz")
        self.assertEqual(set(new), set(expected))
        for n in expected:
            self.assertEqual(len(new[n]), len(expected[n]))
            for a, b in zip(new[n], expected[n]):
                self.assertEqual(a["step"], b["step"])
                for k in MODELS:
                    self.assertAlmostEqual(a[k], b[k], delta=1e-5)
        for p, value in read(DEST/"scores.json").items():
            self.assertEqual(sha(DEST/p), value)
        self.assertEqual(replay(DEST), read(DEST/"summary.json"))

    def test_coordinate_audit(self):
        traces = unpack(DEST/"features.gz")
        checks = unpack(DEST/"control.gz")
        self.assertEqual(set(traces), set(checks))
        for k in checks:
            self.assertEqual([r["step"] for r in checks[k]], [r["step"] for r in traces[k]])
            self.assertLessEqual(max(r["error"] for r in checks[k]), 1e-9)
            self.assertTrue(any(abs(a["rank"]-b["rank"]) > 1.
                                for a, b in zip(traces[k], checks[k])))

    def test_primary_against_pilot_scorer(self):
        # Map each whole setting to a separate letter for the pilot's grouping.
        from src.forecast import MODELS as OLD, score
        from src.pipeline import event_times
        predictions = unpack(DEST/"predictions.gz")
        events = event_times(read(DEST/"test.json"))
        recoded, times = {}, {}
        for name, trace in predictions.items():
            key = chr(64+int(name[1:3]))+name[3:]
            times[key] = events[name]
            recoded[key] = [dict(step=row["step"], **{
                m: row["functional" if m == "compression" else "joint"] for m in OLD
            }) for row in trace]
        reference = score(recoded, times)
        result = read(DEST/"summary.json")
        self.assertAlmostEqual(result["delta"], reference["delta"], places=12)
        for a, b in zip(reference["interval"], result["interval"]):
            self.assertAlmostEqual(a, b, places=12)

    def test_posthoc_replay(self):
        from functional.diagnostic import compare
        result = compare(DEST)
        saved = read(DEST/"posthoc.json")
        self.assertAlmostEqual(result["diagnostic"],
                               read(DEST/"summary.json")["overall"]["diagnostic"])
        self.assertAlmostEqual(result["delta"], saved["delta"], delta=1e-5)
