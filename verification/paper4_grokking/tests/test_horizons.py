import unittest
from collections import defaultdict
from statistics import mean

import numpy as np

from horizons.design import ARCH, END, HORIZONS, LAST, check_design, runs
from horizons.forecast import KEYS, fit, origins, predict, targets
from horizons.pipeline import SCORES, hashes, replay
from horizons.score import alert_summary, bootstrap, run_detail, stratified
from src.pipeline import read, unpack
from src.study import ROOT

DEST = ROOT/"horizons/results"


def synthetic():
    return [dict(step=t, train_acc=1., loss=1/(1+t), rank=100/(100+t))
            for t in range(0, END+1, 100)]


class HorizonDesign(unittest.TestCase):
    def test_fresh_pairs(self):
        check_design()
        grouped = defaultdict(list)
        for fold in ("dev", "test"):
            for r in runs(fold):
                grouped[r["seed"]].append(r)
        self.assertEqual(len(grouped), 78)
        for a, b in grouped.values():
            self.assertEqual((a["arch"], b["arch"]), ARCH)
            for name in ("fold", "cell", "alpha", "width", "decay"):
                self.assertEqual(a[name], b[name])
        self.assertEqual(KEYS["plus_rank"], KEYS["loss"]+("compression",))
        with self.assertRaises(ValueError):
            fit({"T01-0-mlp": []}, {})

    def test_target_boundaries(self):
        self.assertEqual(targets(5000, 5500), [1, 1, 1, 1])
        self.assertEqual(targets(5000, 5600), [0, 1, 1, 1])
        self.assertEqual(targets(5000, 7000), [0, 0, 1, 1])
        self.assertEqual(targets(5000, 8000), [0, 0, 0, 1])
        self.assertEqual(targets(5000, None), [0]*4)
        for t, event in ((5000, 5000), (5000, 4200), (5100, None)):
            with self.assertRaises(ValueError):
                targets(t, event)

    def test_no_lookahead(self):
        trace = synthetic()
        full = list(origins(trace))
        self.assertEqual([p["step"] for p in full], list(range(500, 5001, 100)))
        self.assertEqual(full[:6], list(origins(trace[:11])))
        trace[10]["rank"] = None
        self.assertEqual({p["step"] for p in full}-{p["step"] for p in origins(trace)},
                         {1000, 1500})
        trace[1]["train_acc"] = 0.
        trace[4]["train_acc"] = 0.
        self.assertEqual(next(origins(trace))["step"], 700)

    def test_first_alert_and_no_event(self):
        trace = synthetic()
        rows = [dict(step=p["step"], loss=[float(p["step"] >= 800)]*4,
                     plus_rank=[.5]*4) for p in origins(trace)]
        result = run_detail(trace, rows, 1100)
        self.assertEqual(result["n"], 6)
        self.assertEqual(result["positive"], [5, 6, 6, 6])
        a = alert_summary([result])
        self.assertEqual(a["500"]["plus_rank"], {"false": 1})
        self.assertEqual(a["500"]["loss"], {"hit": 1})
        self.assertEqual(a["1000"]["median_difference"], 300)
        self.assertEqual(a["1000"]["earlier"], 1)
        absent = run_detail(trace, rows, None)
        self.assertEqual(absent["positive"], [0]*4)
        self.assertIsNone(absent["alerts"]["plus_rank"][0]["lead"])
        self.assertEqual(run_detail(trace, rows, 500)["n"], 0)

    def test_cluster_and_setting_weights(self):
        # Opposite gains within a seed must cancel on every resample.
        v = np.array([.1, .2, .3, .4])
        ci = bootstrap({"a": {1: [v, -v], 2: [-v, v]}, "b": {3: [np.zeros(4)]}})
        for bounds in ci.values():
            self.assertEqual(bounds, [0., 0.])
        a = dict(cell="a", loss=[.3]*4, plus_rank=[.1]*4)
        b = dict(cell="b", loss=[.1]*4, plus_rank=[.3]*4)
        self.assertAlmostEqual(stratified([a]*5+[b])["benefit"]["long"], 0.)


class HorizonReceipts(unittest.TestCase):
    def test_reconstruct_without_test_outcomes(self):
        dev = read(DEST/"dev.json")
        traces = unpack(DEST/"features.gz")
        packet = fit({k: traces[k] for k in dev}, dev)
        saved = unpack(DEST/"predictions.gz")
        self.assertTrue(set(dev).isdisjoint(saved))
        self.assertEqual(len(saved), 120)
        for key, expected in saved.items():
            fresh = predict(packet, traces[key])
            for p, q in zip(fresh, expected, strict=True):
                self.assertEqual(p["step"], q["step"])
                for model in KEYS:
                    np.testing.assert_allclose(p[model], q[model], atol=1e-5)

    def test_replay_and_independent_scoring(self):
        self.assertEqual(hashes(DEST, SCORES), read(DEST/"scores.json"))
        result = replay(DEST)
        self.assertEqual(read(DEST/"summary.json"), result)
        traces = unpack(DEST/"features.gz")
        outcomes = read(DEST/"outcomes.json")
        forecasts = unpack(DEST/"predictions.gz")
        groups = defaultdict(list)
        count = 0

        def confirmed(rows, key, threshold):
            return next((rows[i]["step"] for i in range(2, len(rows))
                         if all(x[key] >= threshold for x in rows[i-2:i+1])), float("inf"))

        for spec in runs("test"):
            k = spec["run"]
            start = confirmed(traces[k], "train_acc", .99)
            event = confirmed(outcomes[k], "accuracy", .90)
            by_time = {r["step"]: r for r in forecasts[k]}
            diffs = []
            for t in range(500, LAST+1, 100):
                if start <= t < event:
                    p = by_time[t]
                    diffs.append([(p["loss"][j]-int(event-t <= h))**2 -
                                  (p["plus_rank"][j]-int(event-t <= h))**2
                                  for j, h in enumerate(HORIZONS)])
            if diffs:
                groups[spec["cell"]].append([mean(v) for v in zip(*diffs)])
                count += len(diffs)
        self.assertEqual(count, result["windows"])
        for j, h in enumerate(HORIZONS):
            gain = mean(mean(row[j] for row in rows) for rows in groups.values())
            self.assertAlmostEqual(gain, result["main"]["benefit"][str(h)], places=12)


class CoherenceAudit(unittest.TestCase):
    def test_projection(self):
        from horizons.coherence import project
        np.testing.assert_allclose(project([.1,.2,.3,.4]), [.1,.2,.3,.4])
        np.testing.assert_allclose(project([.1,.8,.2,.9]), [.1,.5,.5,.9])
        np.testing.assert_allclose(project([1,1,1,0]), [.75]*4)

    def test_coherence_replay(self):
        from horizons.coherence import audit, reconcile
        original = unpack(DEST/"predictions.gz")
        constrained = reconcile(original)
        for k, rows in constrained.items():
            self.assertEqual([p["step"] for p in rows], [p["step"] for p in original[k]])
            for row in rows:
                for key in KEYS:
                    self.assertEqual(row[key], sorted(row[key]))
        data = audit(DEST)
        self.assertEqual(data["windows"], read(DEST/"summary.json")["windows"])
        saved = read(DEST/"coherence.json")
        self.assertEqual(data["diagnostic"], saved["diagnostic"])
        for key in KEYS:
            np.testing.assert_allclose(data[key], saved[key], atol=1e-12)
