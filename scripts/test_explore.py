"""Regression checks for both gates before a design can enter a comparison."""
import subprocess
import tempfile
import unittest
from pathlib import Path

from explore import dominates, run, verify


class TestExplore(unittest.TestCase):
    def test_swaps_and_mutated_rtl(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = run(Path("examples/explore/Mux.lean"), Path(tmp), None)
            candidate = (work / "2.sv").read_text()
            (work / "2.sv").write_text(candidate.replace("assign out =", "assign out = !"))
            with self.assertRaises(RuntimeError):
                verify(work, 2)
            self.assertIn("proof did fail", (work / "equivalence-2.log").read_text().lower())

    def test_axiom_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / "Invalid.lean"
            driver.write_text("""import LambdaHDL.Explore
open LambdaHDL LambdaHDL.Explore
axiom pretend : ∀ env, (HExpr.litBit false).eval env = (HExpr.litBit true).eval env
def study : Study .bit := ⟨[], .litBit true, [⟨"bad", .litBit false, pretend⟩]⟩
#export_study study
""")
            result = subprocess.run(["lake", "env", "lean", driver], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("disallowed axioms [pretend]", result.stdout + result.stderr)

    def test_frontier(self):
        a = {"area": 1, "delay": 2}
        self.assertFalse(dominates(a, a))
        self.assertFalse(dominates(a, {"area": 2, "delay": 1}))
        self.assertTrue(dominates(a, {"area": 1, "delay": 3}))


if __name__ == "__main__":
    unittest.main()
