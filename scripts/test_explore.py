"""Regression checks for both gates before a design can enter a comparison."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from lambdahdl_cli.search import search

from lambdahdl_cli.explore import ProofFailure, dominates, emit, run, verify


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

    def test_model_feedback_and_cli_replay(self):
        study = Path("examples/explore/Mux.lean")
        configs = [json.loads(line) for line in study.with_suffix(".proposals.jsonl").read_text().splitlines()]
        replies = [configs[0], configs[0], {"unknown": "choice"}, configs[1]]
        contexts = []

        def respond(model, endpoint, context, choices):
            contexts.append(json.loads(json.dumps(context)))
            return json.dumps(replies[len(contexts) - 1])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch("lambdahdl_cli.search.propose", side_effect=respond):
                self.assertTrue(search(study, root, None, model="test", endpoint="unused", trials=4, replay=None))
            work, = root.iterdir()
            report = json.loads((work / "search.json").read_text())
            expected = ["rejected", "duplicate", "rejected", "verified"]
            self.assertEqual([a["status"] for a in report["attempts"]], expected)
            self.assertEqual(contexts[1]["previous_attempts"][0]["stage"], "lean")
            self.assertFalse((work / "trial-1" / "synth-1.ys").exists())
            self.assertFalse((work / "trial-2" / "Experiment.lean").exists())
            self.assertTrue((work / "trial-4" / "equivalence-1.log").is_file())
            replay_out = root / "offline"
            subprocess.run(["lambda-hdl", "explore", study, "--replay", work / "proposals.jsonl",
                            "--out", replay_out], check=True)
            offline, = replay_out.iterdir()
            replay = json.loads((offline / "search.json").read_text())
            self.assertEqual(replay["candidates"], report["candidates"])
            self.assertEqual(replay["pareto"], report["pareto"])
            self.assertEqual([a["status"] for a in replay["attempts"]], expected)

    def test_incomplete_search_study_fails_before_model_call(self):
        template = Path("examples/explore/Mux.lean")
        base = """import LambdaHDL.Explore
open LambdaHDL LambdaHDL.Explore
def study : Study .bit := ⟨[], .litBit true, [⟨"same", .litBit true, fun _ => rfl⟩]⟩
"""
        tactic = 'macro "prove_candidate" : tactic => `(tactic| rfl)'
        with tempfile.TemporaryDirectory() as tmp, patch("lambdahdl_cli.search.propose") as model:
            root = Path(tmp)
            study = root / "Incomplete.lean"
            study.with_suffix(".search.json").write_text(template.with_suffix(".search.json").read_text())
            cases = [(tactic, "Unknown identifier `propose`"),
                     ("def propose (_ : List Nat) := HExpr.litBit true", "unknown tactic"),
                     ("def propose := true\n" + tactic, "type mismatch")]
            for hooks, diagnostic in cases:
                with self.subTest(diagnostic=diagnostic):
                    study.write_text(base + hooks + "\n")
                    with self.assertRaises(ProofFailure) as err:
                        search(study, root, None, model="test", endpoint="unused", trials=3, replay=None)
                    self.assertIn(diagnostic.lower(), str(err.exception).lower())
                    model.assert_not_called()

    def test_enumeration_covers_every_setting_without_a_model(self):
        study = Path("examples/explore/Mux.lean")
        with tempfile.TemporaryDirectory() as tmp, patch("lambdahdl_cli.search.propose") as model:
            root = Path(tmp)
            self.assertTrue(search(study, root, None, model=None, endpoint=None, trials=None,
                                   replay=None, exhaustive=True))
            report = json.loads(next(root.glob("*/search.json")).read_text())
            self.assertEqual((report["settings_tried"], report["space_size"]), (8, 8))
            self.assertEqual([a["status"] for a in report["attempts"]],
                             ["verified", "verified", "rejected", "rejected",
                              "rejected", "rejected", "verified", "verified"])
            model.assert_not_called()
            self.assertEqual(len({tuple(a["settings"].values()) for a in report["attempts"]}), 8)
            capped = root / "limited"
            subprocess.run(["lambda-hdl", "explore", study, "--enumerate", "--trials", "1",
                            "--out", capped], check=True)
            prefix = json.loads(next(capped.glob("*/search.json")).read_text())
            self.assertEqual((prefix["settings_tried"], prefix["space_size"]), (1, 8))
            self.assertEqual(prefix["attempts"][0]["settings"], report["attempts"][0]["settings"])

    def test_egraph_mux_and_wrong_wiring(self):
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["lambda-hdl", "explore", "examples/explore/Select.lean", "--egraph",
                            "--out", tmp], check=True)
            work, = Path(tmp).glob("run-*")
            stats = json.loads((work / "egraph.json").read_text())
            self.assertEqual(stats["new_alternatives"], 1)
            self.assertEqual(json.loads((work / "names.json").read_text()), ["reference", "egraph-unit"])
            body = (work / "Experiment.lean").read_text().split("#export_study")[0]
            mux = "(HExpr.mux (HExpr.bitRef (EGraph.portName study.inputs 0))"
            self.assertIn(mux, body)
            miswired = body.replace(mux, mux.replace("inputs 0", "inputs 1"))
            with self.assertRaises(ProofFailure):
                emit(work, miswired, "egraphStudy")

    def test_egraph_constant_and_unsupported_word_expression(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Study.lean"
            header = "import LambdaHDL.Explore\nopen LambdaHDL LambdaHDL.Explore\n"
            source.write_text(header + "def study : Study .bit := ⟨[], .litBit true, []⟩\n")
            subprocess.run(["lambda-hdl", "explore", source, "--egraph", "--out", tmp], check=True)
            work, = Path(tmp).glob("run-*")
            self.assertEqual(json.loads((work / "names.json").read_text()), ["reference"])
            source.write_text(header + "def study : Study .bit := ⟨[], .bvEq (.litBV 0#3) (.litBV 1#3), []⟩\n")
            with self.assertRaisesRegex(ValueError, "e-graph search supports Boolean"):
                run(source, Path(tmp), None, egraph=True)

    def test_frontier(self):
        a = {"area": 1, "delay": 2}
        self.assertFalse(dominates(a, a))
        self.assertFalse(dominates(a, {"area": 2, "delay": 1}))
        self.assertTrue(dominates(a, {"area": 1, "delay": 3}))


if __name__ == "__main__":
    unittest.main()
