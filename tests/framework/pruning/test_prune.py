"""Quick controls independent of the actual fresh Lean replays."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import account
import prune


class PruningControls(unittest.TestCase):
    def test_singletons_and_union(self):
        for scope in prune.PACKAGES.values():
            original = prune.materialize(scope, [])
            candidates = [e for e in prune.ENTRIES if e.module in scope]
            for edits in [[e] for e in candidates] + [[e for e in candidates if not e.failure]]:
                variant = prune.materialize(scope, edits)
                prune.integrity(scope, edits, variant)
                with TemporaryDirectory() as temp:
                    prune.edit_log(Path(temp), original, variant, edits)
                delta = sum(account.spelling(e.remove)["tokens"] for e in edits)
                before = account.charge(scope, [])
                after = account.charge(scope, edits)
                for k in ("U.tokens", "M.tokens"):
                    total = sum(row["cost"][k] for row in before.values())
                    self.assertEqual(total - sum(row["cost"][k] for row in after.values()), delta)

    def test_hidden_change(self):
        e = next(e for e in prune.ENTRIES if e.label == "other-items")
        for module, old, new in [("TrialOwnerLaunch", "· = 42", "· = 43"),
                                 ("TrialRegistration", "get read", "read get"),
                                 ("TrialOwnerLaunchB", "import TrialRegistration", "import Extra")]:
            variant = prune.materialize(prune.UNIQUE, [e])
            variant[module] = variant[module].replace(old, new)
            with self.assertRaisesRegex(ValueError, "changed observable"):
                prune.integrity(prune.UNIQUE, [e], variant)

    def test_relabelled_deletion(self):
        trial = prune.materialize(prune.SCAN, [])
        with self.assertRaisesRegex(ValueError, "changed observable"):
            prune.integrity(prune.SCAN, [prune.ENTRIES[0]], trial)
        with self.assertRaisesRegex(ValueError, "unregistered"):
            prune.integrity(prune.SCAN, [prune.ENTRIES[0]] * 2, trial)


if __name__ == "__main__":
    unittest.main()
