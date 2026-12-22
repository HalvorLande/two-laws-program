import unittest

import torch

from invariance.audit import ALTERNATIVES, change_coordinates, check
from invariance.report import changes, flipped, report
from src.model import Addition, P
from src.pipeline import read, unpack
from src.study import ROOT


class CoordinateAudit(unittest.TestCase):
    def test_exact_outputs_and_metrics(self):
        with torch.random.fork_rng():
            torch.manual_seed(135)
            x = torch.cartesian_prod(torch.arange(P), torch.arange(P))
            for arch in ("mlp", "transformer"):
                model = Addition(arch, 16).eval()
                result = check(model, x[::30], x)
                self.assertGreater(abs(result["original"]["raw"] -
                                       result["transformed"]["raw"]), 1.)
                for name in ALTERNATIVES:
                    self.assertAlmostEqual(result["original"][name],
                                           result["transformed"][name], delta=1e-9)
                with self.assertRaises(ValueError):
                    change_coordinates(model, torch.zeros_like(model.head.weight[0]))

    def test_trailing_change(self):
        def row(a, b):
            return dict(original=dict(raw=a, weighted=2, standardized=2, contribution=2),
                        transformed=dict(raw=b))
        self.assertTrue(flipped(changes(row(5, 1), row(4, 2))))
        self.assertFalse(flipped(changes(row(5, 1), row(4, 0.8))))
        self.assertFalse(flipped(changes(row(5, 1), row(5, 2))))

    def test_saved_audit(self):
        path = ROOT / "invariance"
        result = report(unpack(path/"ranks.json.gz"))
        saved = read(path/"summary.json")
        pilot = read(ROOT/"results"/"summary.json")
        for arch in ("mlp", "transformer", "both"):
            for group in ("all", "eligible"):
                self.assertEqual(result["summary"][arch][group], saved["summary"][arch][group])
        self.assertEqual(result["summary"]["both"]["all"]["n"], 70*46)
        self.assertEqual(result["summary"]["both"]["eligible"]["n"], 612)
        self.assertEqual(result["timing"], saved["timing"])
        self.assertEqual(result["sensitivity"], saved["sensitivity"])
        self.assertEqual(result["timing"]["I214"], dict(raw=1900, rescaled=4300))
        self.assertEqual(pilot["timing"]["I214"]["event"], 2300)
        for key, score in result["scores"].items():
            self.assertAlmostEqual(score["overall"], saved["scores"][key]["overall"], delta=1e-6)
        self.assertAlmostEqual(result["scores"]["frozen_raw"]["overall"],
                               pilot["brier"]["compression"], delta=1e-8)
        self.assertAlmostEqual(result["scores"]["joint"]["overall"],
                               pilot["brier"]["joint"], delta=1e-8)

    def test_two_unit_constant_function(self):
        # Four one-hot inputs, a two-unit ReLU layer, scalar output.
        from selection.metrics import ranks
        h = torch.tensor([[2., 2.], [0., 2.], [2., 0.], [0., 0.]])
        w = torch.tensor([[1., 1.]])
        def state(d):
            d = torch.tensor([d], dtype=h.dtype)
            self.assertTrue(torch.equal((h*d) @ (w/d).T, h @ w.T))
            return ranks(h*d, w/d)
        first = dict(original=state([2, 1]), transformed=state([2, 2]))
        last = dict(original=state([1, 1]), transformed=state([1, 2]))
        c = changes(first, last)
        self.assertTrue(flipped(c))
        for k in ALTERNATIVES:
            self.assertAlmostEqual(c[k], 0., delta=1e-12)
