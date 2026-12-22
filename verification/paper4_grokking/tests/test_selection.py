import unittest

import torch

from selection.metrics import ranks, representations
from selection.rules import CFG, choice, settings, task


class RuleChoice(unittest.TestCase):
    def test_identical_training_truth_and_complementary_test(self):
        for spec in settings():
            x, a, b = task(spec)
            same = a == b
            self.assertEqual(len(torch.unique(x, dim=0)), 256)
            self.assertEqual(same.sum().item(), 128)
            self.assertEqual(a[same].sum().item(), 0)
            self.assertEqual(a[~same].sum().item(), 0)
            self.assertTrue(torch.equal(a[~same], -b[~same]))
            plain, left, right = task(dict(spec, scale=1))
            self.assertTrue(torch.equal(plain, x.sign()))
            self.assertTrue(torch.equal(a, left) and torch.equal(b, right))

    def test_seeds_and_tie_band(self):
        n = CFG["seeds_per_cell"]
        seeds = [CFG["first_blind_seed"] + s["index"] * n + i
                 for s in settings() for i in range(n)]
        self.assertFalse(set(seeds) & set(CFG["reference_seeds"]))
        self.assertEqual(len(set(seeds)), 256)
        self.assertEqual(choice(98, 100), .5)
        self.assertEqual(choice(97, 100), 1.)
        self.assertEqual(choice(100, 97), 0.)

    def test_scale_split_permutation_and_inactive_unit(self):
        g = torch.Generator().manual_seed(15)
        h = torch.randn(20, 8, generator=g, dtype=torch.double).relu()
        w = torch.randn(3, 8, generator=g, dtype=torch.double)
        d = 2.0 ** torch.arange(-4, 4).double()
        r = ranks(h, w)
        changed = ranks((h*d).flip(1), (w/d).flip(1))
        self.assertGreater(abs(r["raw"] - changed["raw"]), 1.)
        for key in ("contribution", "standardized", "weighted"):
            self.assertAlmostEqual(r[key], changed[key])
        # Duplicate one neuron, splitting its outgoing vector 1:3.
        split_h = torch.cat([h, h[:, :1], torch.zeros_like(h[:, :1])], dim=1)
        split_w = torch.cat([w, .75*w[:, :1], w[:, :1]], dim=1)
        split_w[:, 0] *= .25
        torch.testing.assert_close(h @ w.T, split_h @ split_w.T)
        before = representations(h, w)["contribution"]
        after = representations(split_h, split_w)["contribution"]
        torch.testing.assert_close(before @ before.T, after @ after.T)
        self.assertAlmostEqual(r["contribution"], ranks(split_h, split_w)["contribution"])
        self.assertIsNone(ranks(h, w*0)["contribution"])


class ReceiptsAndInterventions(unittest.TestCase):
    def test_blind_scores_and_screen(self):
        import json
        from selection.disagreement import grid, compare, sources
        from selection.rules import HERE, digest, provenance, score
        root = HERE / "receipts"
        refs = json.loads((root / "frozen.json").read_text())
        trials = json.loads((root / "observations.json").read_text())
        self.assertEqual(refs["files"], provenance())
        self.assertEqual(trials["frozen"], digest(root / "frozen.json"))
        self.assertEqual(score(refs["cells"], trials["cells"]),
                         json.loads((root / "scores.json").read_text()))
        screen = json.loads((root / "screen.json").read_text())
        follow = json.loads((root / "followup.json").read_text())
        self.assertEqual(screen["files"], sources())
        self.assertEqual(follow["screen"], digest(root / "screen.json"))
        self.assertEqual([c["setting"] for c in screen["cells"]], list(grid()))
        self.assertEqual(follow["result"], compare(screen["cells"], follow["runs"]))

    def test_restoration_and_masks(self):
        import json
        from selection.rules import HERE, CONFIG, digest
        from selection.interventions import PLAN, remove_and_restore, summarize
        from selection.matched import match
        import numpy as np
        root = HERE / "receipts"
        data = json.loads((root / "interventions.json").read_text())
        repaired = json.loads((root / "matched.json").read_text())
        self.assertEqual(data["config"], digest(CONFIG))
        self.assertEqual(repaired["original"], digest(root / "interventions.json"))
        self.assertEqual(repaired["plan"], digest(HERE / "FOLLOWUP.md"))
        for packet in (data, repaired):
            self.assertEqual(packet["summary"], summarize(packet["runs"]))
        for name, record in repaired["runs"].items():
            point = record["surgery"][0]
            self.assertEqual(point["units"], data["runs"][name]["surgery"][-1]["units"])
            self.assertEqual(point["matched"], len(point["masks"]) == PLAN["matched"]
                             and max(point["errors"]) <= PLAN["tolerance"])
            self.assertEqual(len(set(map(tuple, point["masks"]))), len(point["masks"]))
            self.assertNotIn(sorted(point["units"]), point["masks"])
            for key in ("train", "outcome"):
                v = point[key]
                self.assertEqual(v["intact"], v["restored"])
                self.assertAlmostEqual(np.mean(v["controls"])-v["removed"], v["excess"])
        h = torch.eye(32)
        target = torch.arange(8)
        controls = match(np.ones(32), target.numpy(), seed=10)
        with torch.no_grad():
            result = remove_and_restore(torch.nn.Identity(), h, h.mean(0), target,
                                        controls, torch.arange(32))
        self.assertEqual(result["intact"], result["restored"])
        self.assertLess(result["removed"], result["intact"])
        self.assertTrue(torch.equal(h, torch.eye(32)))

    def test_paired_start_and_replay(self):
        import json
        from selection.rules import HERE, digest
        from selection.pairs import rescaled, minimum_squared_norm, summarize
        from selection.disagreement import selected
        from torch import nn
        torch.manual_seed(104)
        net = nn.Sequential(nn.Linear(8, 32), nn.ReLU(), nn.Linear(32, 1))
        x = torch.randn(100, 8)
        with torch.no_grad():
            for scale in (.125, 8.):
                other = rescaled(net, scale)
                self.assertTrue(torch.equal(other(x), net(x)))
                self.assertAlmostEqual(minimum_squared_norm(net), minimum_squared_norm(other))
            with self.assertRaises(ValueError):
                rescaled(net, -1)
        root = HERE / "receipts"
        packet = json.loads((root / "pairs.json").read_text())
        self.assertEqual(packet["plan"], digest(HERE / "PAIRS.md"))
        self.assertEqual(packet["screen"], digest(root / "screen.json"))
        self.assertEqual(packet["summary"], summarize(packet["cells"]))
        screen = json.loads((root / "screen.json").read_text())
        self.assertEqual([x["setting"] for x in packet["cells"]],
                         [x["setting"] for x in selected(screen["cells"])])
        seeds = [t["seed"] for x in packet["cells"] for t in x["trials"]]
        self.assertEqual(len(seeds), 16 * len(packet["cells"]))
        self.assertEqual(len(set(seeds)), len(seeds))
        self.assertGreaterEqual(min(seeds), 10000)

    def test_optimizer_compensation(self):
        import json
        from selection.compensate import comparison, summarize
        from selection.rules import HERE, digest
        data = task(dict(a=2, b=4, scale=2.5))
        tiny = comparison(*data, {"seed": 12096}, steps=12)
        self.assertEqual(tiny["max_error"], 0.)
        root = HERE / "receipts"
        paired = json.loads((root / "pairs.json").read_text())
        restored = json.loads((root / "compensation.json").read_text())
        self.assertEqual(restored["pairs"], digest(root / "pairs.json"))
        self.assertEqual(restored["summary"], summarize(restored["cells"]))
        self.assertEqual(len(paired["cells"]), len(restored["cells"]))
        for x, y in zip(paired["cells"], restored["cells"]):
            self.assertEqual(x["setting"], y["setting"])
            self.assertEqual(len(x["trials"]), len(y["trials"]))
            for t, check in zip(x["trials"], y["trials"]):
                self.assertEqual(t["seed"], check["seed"])
                self.assertEqual(t["base"]["share"], check["shares"]["base"])
                self.assertEqual(check["different_comparisons"], 0)
