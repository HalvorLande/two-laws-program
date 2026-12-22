"""Fast Paper 4 smoke test, without training the pilot."""
from pathlib import Path
import unittest

if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(str(Path(__file__).parent / "tests"))
    if not suite.countTestCases():
        raise RuntimeError("no tests discovered")
    raise SystemExit(not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful())
