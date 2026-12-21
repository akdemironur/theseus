"""Synthetic public commitments only. No Git query, review manifest or transfer."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lock

b1, policy = lock.snapshot, lock.selection
ROOT = Path(lock.__file__).resolve().parents[3]
ENGINE = "Theseus/Framework.lean"


def digest(data):
    return sha256(data).hexdigest()


def proposal():
    roles = {}
    for key in policy.LOCK.split():
        roots = lock.MINIMUM.get(key, set()) | {f"public/{key}.md"}
        roles[key] = dict(files=sorted(roots))
        if key in ("engine", "fallback"):
            roles[key] = dict(files=sorted([b1.VERSION, ENGINE]), options=[key + ".toml"],
                              evidence=[key + ".md"])
    names = {p for groups in roles.values() for paths in groups.values() for p in paths}
    names.update([b1.SELF, lock.TRANSFER + "lock.py", "unrelated.cpp", "empty"])
    files = {}
    for path in sorted(names):
        data = b"" if path == "empty" else path.encode()
        files[path] = dict(mode="100644", blob=digest(f"blob {len(data)}\0".encode() + data),
                           bytes=len(data), sha256=digest(data))
    source = dict(commit="1" * 64, tree="2" * 64, files=files)
    checks = dict(publicPolicies={lock.MATRIX: policy.MATRIX, lock.PANEL: policy.PANEL},
                  publicClient=policy.SCRIPT, logicEntries=10)
    plan = dict(schema=b1.SCHEMA, kind="git-objects", source=source, count=len(files), checks=checks,
                sourceSha256=digest(b1.encoded(source)))
    rev = dict(commit=source["commit"], tree=source["tree"], sourceSha256=plan["sourceSha256"],
               planSha256=digest(b1.encoded(plan)))
    review = dict(schema=lock.SCHEMA, revision=rev, roles=roles, lock={})
    return review, plan


def seal(review, plan):
    files = plan["source"]["files"]
    for key, groups in review["roles"].items():
        bound = {group: {p: files[p] for p in paths} for group, paths in groups.items()}
        claim = dict(role=key, inputs=bound, schema=review["schema"], revision=review["revision"])
        review["lock"][key] = digest(json.dumps(claim, sort_keys=True, separators=(",", ":")).encode())
    return policy.digest(review["lock"])


class Locks(unittest.TestCase):
    def setUp(self):
        self.review, self.plan = proposal()
        self.pin = seal(self.review, self.plan)
        self.enterContext(patch.multiple(b1, ROOT=ROOT, __file__=str(ROOT / b1.SELF)))
        self.enterContext(patch.object(policy, "__file__", str(ROOT / lock.TRANSFER / "selection.py")))
        for mod, key in [(b1, "git"), (b1, "disk"), (policy, "public"), (policy, "check_script")]:
            self.enterContext(patch.object(mod, key, side_effect=AssertionError(key)))
        self.roster = self.enterContext(patch.object(b1, "roster", return_value=self.plan))
        self.reader = self.enterContext(patch.object(b1, "regular", side_effect=lambda path, _:
                                        (path.relative_to(ROOT).as_posix().encode(), 0o644)))

    def test_git_only(self):
        result = lock.check(self.review, self.pin)
        self.assertEqual((23, 0, self.pin), (result["roles"], result["transferCredit"], result["lockSha256"]))
        self.roster.assert_called_once_with(False)
        self.assertEqual(self.reader.call_count, 3)

    def test_resealed_drift(self):
        for field in ["commit", "tree", "mode", "blob", "bytes", "sha256", "unrelated", "checks"]:
            plan = deepcopy(self.plan)
            source = plan["source"]
            if field in ("commit", "tree"):
                source[field] = "5" * 64
            elif field == "checks":
                plan["checks"]["logicEntries"] += 1
            elif field == "unrelated":
                source["files"]["unrelated.cpp"]["bytes"] += 1
            else:
                source["files"][ENGINE][field] = {"mode": "100755", "bytes": 1}.get(field, "6" * 64)
            plan["sourceSha256"] = digest(b1.encoded(source))
            self.roster.return_value = plan
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "revision"):
                lock.check(self.review, self.pin)
            moved = dict(self.review, revision=lock.revision(plan))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "commitment"):
                lock.check(moved, self.pin)

    def test_misreported_blob_under_exact_revision(self):
        for key in ["sha256", "blob", "mode", "bytes"]:
            plan = deepcopy(self.plan)
            del plan["source"]["files"][ENGINE][key]
            review = deepcopy(self.review)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "engine commitment"):
                lock.check(review, seal(review, plan))

    def test_all_roles_and_groups(self):
        for role, groups in self.review["roles"].items():
            for key in groups:
                review = deepcopy(self.review)
                names = review["roles"][role][key]
                names.append("unrelated.cpp")
                names.sort()
                with self.subTest(role=role, group=key), self.assertRaisesRegex(ValueError, role + " commitment"):
                    lock.check(review, self.pin)

    def test_bad_names(self):
        for names in [[], [0], ["missing"], ["empty"], ["./" + ENGINE], [ENGINE, ENGINE],
                      ["unrelated.cpp", ENGINE], ["public/../" + ENGINE]]:
            review = deepcopy(self.review)
            review["roles"]["rules"]["files"] = names
            with self.subTest(names=names), self.assertRaisesRegex(ValueError, "rules files"):
                lock.check(review, self.pin)

    def test_resealed_roots_and_branch(self):
        for role in lock.MINIMUM:
            review = deepcopy(self.review)
            review["roles"][role]["files"] = ["unrelated.cpp"]
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, "missing public roots"):
                lock.check(review, seal(review, self.plan))
        self.review["roles"]["engine"]["options"] = ["fallback.toml"]
        with self.assertRaisesRegex(ValueError, "indistinguishable"):
            lock.check(self.review, seal(self.review, self.plan))

    def test_copied_options(self):
        files = self.plan["source"]["files"]
        files["engine.toml"] = files["fallback.toml"].copy()
        self.plan["sourceSha256"] = digest(b1.encoded(self.plan["source"]))
        self.review["revision"] = lock.revision(self.plan)
        with self.assertRaisesRegex(ValueError, "indistinguishable"):
            lock.check(self.review, seal(self.review, self.plan))

    def test_swaps_and_additions(self):
        review = deepcopy(self.review)
        commitments = review["lock"]
        commitments["engine"], commitments["fallback"] = commitments["fallback"], commitments["engine"]
        with self.assertRaisesRegex(ValueError, "policy lock"):
            lock.check(review, self.pin)
        with self.assertRaisesRegex(ValueError, "engine commitment"):
            lock.check(review, policy.digest(commitments))
        with self.assertRaisesRegex(ValueError, "review fields"):
            lock.check(dict(self.review, events=[]), self.pin)
        del self.review["roles"]["rules"]
        with self.assertRaisesRegex(ValueError, "roles fields"):
            lock.check(self.review, self.pin)

    def test_reader_and_snapshot(self):
        self.reader.side_effect = lambda *_: (b"other", 0o644)
        with self.assertRaisesRegex(ValueError, "reader bytes"):
            lock.check(self.review, self.pin)
        self.plan["checks"]["publicClient"] = "9" * 64
        with self.assertRaisesRegex(ValueError, "selection pins"):
            lock.check(self.review, self.pin)
        self.plan["kind"] = "prebuild-disk"
        with self.assertRaisesRegex(ValueError, "Git plan"):
            lock.check(self.review, self.pin)


if __name__ == "__main__":
    unittest.main()
