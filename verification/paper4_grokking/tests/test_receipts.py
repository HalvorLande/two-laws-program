import unittest

from src.forecast import MODELS, develop, features, predict
from src.pipeline import event_times, read, summarize, unpack, verify
from src.study import ROOT, cells, digest


class Receipts(unittest.TestCase):
    def test_portable_replay(self):
        dest = ROOT / "results"
        self.assertEqual(summarize(dest), read(dest / "summary.json"))
        paired = read(dest / "switch.json")
        self.assertEqual(paired["plan"], digest((ROOT / "configs/paired-pilot.json").read_bytes()))
        for pair in paired["pairs"].values():
            control, switched = pair["control"]["trace"], pair["switched"]["trace"]
            self.assertEqual(control[0], switched[0])
            self.assertEqual(switched[-1]["accuracy"] - control[-1]["accuracy"], pair["change"])

    def test_refit_without_evaluation_outcomes(self):
        dest = ROOT / "results"
        verify(dest)
        diagnostics = unpack(dest / "features.json.gz")
        dev = {r["run"]: list(features(r, diagnostics[r["run"]])) for r in cells("dev")}
        models = develop(dev, event_times(read(dest / "dev.json")))
        stored = read(dest / "predictions.json")
        for r in cells("test"):
            name = r["run"]
            values = predict(models, list(features(r, diagnostics[name])))
            self.assertEqual(len(values), len(stored[name]))
            for old, new in zip(stored[name], values):
                self.assertEqual(old["step"], new["step"])
                for model in MODELS:
                    self.assertAlmostEqual(old[model], new[model], delta=1e-5)
