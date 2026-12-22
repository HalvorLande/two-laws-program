import unittest

import torch

from src.data import labels, split
from src.forecast import DYNAMIC, MODELS, features, label, onset, predict, score
from src.model import Addition, P
from src.probes import accuracy, bits, decoder, rank, restrict, spectrum
from src.study import CFG, cells
from src.train import setup, update


class Pilot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        torch.set_num_threads(1)

    def test_grouping_balance_and_replay(self):
        for fraction in (.3, .5):
            data = split(17, fraction)
            again = split(17, fraction)
            seen = set()
            for key, x in data.items():
                self.assertTrue(torch.equal(x, again[key]))
                pairs = set(map(tuple, x.tolist()))
                self.assertTrue(all((b, a) in pairs for a, b in pairs))
                self.assertFalse(seen & pairs)
                self.assertTrue((labels(x).bincount() > 0).all())
                seen.update(pairs)
            self.assertEqual(len(seen), P**2)
            self.assertLess(abs(len(data["train"]) - fraction * P**2), 2)

    def test_fresh_seeds_and_settings(self):
        for fields in [("seed",), ("width", "alpha", "decay")]:
            dev, test = [{tuple(r[k] for k in fields) for r in cells(fold)}
                         for fold in ("dev", "test")]
            self.assertFalse(dev & test)

    def test_replay_and_symmetry(self):
        x = split(8, .3)["train"][:80]
        for arch in ("mlp", "transformer"):
            run = dict(seed=8, width=16, arch=arch, decay=.1)
            m, opt, g = setup(run, CFG)
            update(m, opt, g, x, 32)
            m2, opt2, g2 = setup(run, CFG)
            update(m2, opt2, g2, x, 32)
            self.assertTrue(torch.equal(m(x), m2(x)))
            torch.testing.assert_close(m(x), m(x.flip(1)), atol=1e-6, rtol=1e-5)
            perm = torch.randperm(64)
            with torch.no_grad():
                for v in (m2.ff[0].weight, m2.ff[0].bias):
                    v.copy_(v[perm])
                out = m2.head if arch == "mlp" else m2.ff[2]
                out.weight.copy_(out.weight[:, perm])
            torch.testing.assert_close(m(x), m2(x), atol=1e-6, rtol=1e-5)

    def test_synthetic_circuit_and_lookup(self):
        y = torch.arange(P).repeat(4)
        angle = torch.arange(P, dtype=torch.float64) * (2 * torch.pi * 7 / P)
        ring = torch.stack((angle.sin(), angle.cos()), 1)
        modes, fraction = spectrum(ring, 1)
        self.assertEqual(modes.tolist(), [7])
        self.assertAlmostEqual(fraction, 1.)
        self.assertAlmostEqual(rank(ring), 2.)
        self.assertAlmostEqual(rank(3 * ring.flip(1)), 2.)
        self.assertIsNone(rank(torch.ones(8, 5)))
        self.assertAlmostEqual(rank(torch.eye(P)), P-1)
        logits = 100 * ring[y] @ ring.T
        kept, removed = restrict(logits, modes)
        self.assertEqual(accuracy(kept, y), 1.)
        torch.testing.assert_close(kept + removed, logits)
        self.assertGreater(bits(removed, y), bits(kept, y) + 2)
        x = torch.eye(P)[y]
        _, clean = decoder(x, y, x, CFG)
        _, shuffled = decoder(x, y.roll(1), x, CFG)
        self.assertEqual(accuracy(clean, y), 1.)
        self.assertEqual(accuracy(shuffled, y), 0.)
        lookup = torch.eye(2 * P)
        train, unseen = decoder(lookup[:P], y[:P], lookup[P:], CFG)
        self.assertEqual(accuracy(train, y[:P]), 1.)
        self.assertLess(accuracy(unseen, y[:P]), .02)

    def test_events_and_followup(self):
        rows = [dict(step=i*100, a=x) for i, x in enumerate([1, 0, .9, 1, 1])]
        self.assertEqual(onset(rows, "a", .9), 400)
        self.assertIsNone(onset(rows[:-1], "a", .9))
        with self.assertRaises(ValueError):
            onset(rows[::-1], "a", .9)
        self.assertEqual(label(4000, 5000), 1)
        self.assertEqual(label(3900, 5000), 0)
        self.assertEqual(label(4000, None), 0)
        self.assertIsNone(label(4100, 4200))
        self.assertIsNone(label(2000, 2000))

    def test_no_future_or_outcome_leakage(self):
        run = next(cells("test"))
        rows = [dict(step=t, train_acc=1, rank=3, gain=-1, ratio=-1/3,
                     **dict.fromkeys(DYNAMIC, 1)) for t in range(0, 1100, 100)]
        models = {m: dict(mean=[0]*len(k), std=[1]*len(k), theta=[.1]*(len(k)+1))
                  for m, k in MODELS.items()}
        def forecast():
            return predict(models, list(features(run, rows)))
        before = forecast()
        self.assertEqual(before[0]["step"], 500)
        for r in rows:
            r["outcome"] = 1
        self.assertEqual(before, forecast())
        rows[-1]["rank"] = 0
        self.assertEqual(before[:-1], forecast())

    def test_equal_setting_weights(self):
        def row(t, p):
            return dict(step=t, **dict.fromkeys(MODELS, p))
        pred = {"A1": [row(500, 1)], "A2": [row(500, 0), row(600, 0)],
                "B1": [row(500, 0)], "C1": []}
        result = score(pred, dict.fromkeys(pred, None))
        self.assertEqual(result["brier"]["joint"], .25)
        self.assertEqual(result["interval"], [0, 0])
        self.assertEqual(result["runs"]["C1"]["n"], 0)
