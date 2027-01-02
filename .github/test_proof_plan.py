import unittest

from proof_plan import GROUPS, REVIEWED, plan, schedule, successful_push


class ProofPlan(unittest.TestCase):
    def setUp(self):
        self.base = {
            path: b"100644 blob original"
            for path in (
                "justfile",
                "README.md",
                "bounds/five/five.tex",
                "bounds/degree/Rows1.lean",
                "bounds/hexagon/Pairs.lean",
                "bounds/crown/Petals.lean",
                "bounds/four/Local.lean",
                "bounds/four/Four.lean",
                "bounds/five/Five.lean",
                "bounds/lean-toolchain",
                "bounds/hexagon/plan.txt",
                "bounds/verify.sh",
                "bounds/degree/wall.py",
                ".github/workflows/verify.yml",
            )
        }

    def test_only_a_successful_main_push_counts(self):
        run = {
            "event": "push",
            "head_branch": "main",
            "head_sha": REVIEWED,
            "path": ".github/workflows/verify.yml",
            "status": "completed",
            "conclusion": "success",
        }
        self.assertTrue(successful_push(run, REVIEWED))
        for key in run:
            self.assertFalse(successful_push({**run, key: "other"}, REVIEWED))

    def test_schedule(self):
        self.assertEqual(schedule(["verify"]), (["verify"], False))
        self.assertEqual(schedule([]), ([], False))
        self.assertEqual(schedule(["degree"]), (["degree"], False))
        self.assertEqual(schedule(["hexagon"]), ([], True))
        self.assertEqual(
            schedule(GROUPS),
            (["quarter", "degree crosscheck", "four five crown uniform"], True),
        )

    def test_fallbacks(self):
        self.assertEqual(plan(self.base, self.base, None), list(GROUPS))
        for path in (
            "bounds/lean-toolchain",
            "bounds/hexagon/plan.txt",
            "bounds/verify.sh",
            "bounds/degree/wall.py",
            "future",
            ".github/workflows/verify.yml",
        ):
            self.assertEqual(self.selected(path), list(GROUPS))
        self.assertEqual(self.selected("justfile"), ["verify"])
        for blob in (b"120000 blob fake", b"100755 blob fake"):
            self.assertEqual(self.selected("README.md", blob), list(GROUPS))
        deleted = self.base.copy()
        del deleted["bounds/four/Four.lean"]
        self.assertEqual(plan(self.base, deleted, self.base), list(GROUPS))

    def selected(self, path, blob=b"100644 blob fake"):
        return plan(self.base, {**self.base, path: blob}, self.base)

    def test_closures(self):
        self.assertEqual(self.selected("bounds/five/five.tex"), [])
        self.assertEqual(self.selected("bounds/degree/Rows1.lean"), ["degree"])
        self.assertEqual(
            self.selected("bounds/hexagon/Pairs.lean"), ["hexagon", "degree crosscheck"]
        )
        self.assertEqual(
            self.selected("bounds/crown/Petals.lean"),
            ["quarter", "four five crown uniform"],
        )
        self.assertEqual(
            self.selected("bounds/four/Local.lean"), ["quarter", "four five uniform"]
        )

    def test_drift_after_merge_and_reverts(self):
        drift = {**self.base, "bounds/five/Five.lean": b"100644 blob fake"}
        self.assertEqual(plan(self.base, drift, drift), ["five"])
        self.assertEqual(plan(self.base, self.base, drift), ["five"])


if __name__ == "__main__":
    unittest.main()
