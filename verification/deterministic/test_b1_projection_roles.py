"""Synthetic handoffs from a named single-slot reader. No runs or project inputs."""
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest


def disallow_process(event, args):
    if event in {"subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.fork", "socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(disallow_process)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd()/"verification/deterministic")]
import b1_checkpoint_join as cp
sys.path.insert(0, str(HERE))
import b1_complete as delivery
from b1_complete import key


def fixture(row="loop-cleanup", protocol="compare"):
    slot = dict(row=row, protocol=protocol, case="example", arm="one", condition=None,
                slot=key([row, protocol]), controls=["proof:lost", "proof:unpaid"], replay=["operation", "link"])
    owner = "slot/" + slot["slot"]
    stamp = dict(sha256=key("outer"))
    entry = dict(owner=owner, keys=[owner], handler=row, reader="b1_"+row.replace("-", "_")+".check")
    # Reordered dictionaries model canonical JSON reconstruction. The two control
    # keys intentionally share a proof, as in the growth loop-cleanup comparison.
    result = dict(status=row+"-projection", acceptance=False, newBodyCredits=0, missingRoles=[],
                  observation=stamp["sha256"], slot=deepcopy(slot), observed={"checks":["probe", "caller"]},
                  controls={"proof:unpaid":"Same.refusal", "proof:lost":"Same.refusal"},
                  endpoints=dict(link=["Trial.close", "Trial.safe"], operation="Trial.op"),
                  projections={"Audit":key("source")}, elapsed={"durationNs":1}, prices={"tokens":1})
    child = dict(key=owner, policy=key(slot), disposition="checked", evidence=["observed"],
                 controls=[["proof:lost", ["controls", "proof:lost"]], ["proof:unpaid", ["controls", "proof:unpaid"]]],
                 replay=[["operation", ["endpoints", "operation"]], ["link", ["endpoints", "link"]]])
    obs = cp.Checked(owner, stamp.copy(), entry["reader"], result, [child])
    ctx = SimpleNamespace(slots={owner:slot}, outer=dict(stamps={owner:stamp}))
    return ctx, entry, obs


def checkpoint(ctx, entry, obs):
    return cp.checked_owner(obs, entry, ctx.outer["stamps"], ctx.slots, ["pilot", "a5-check"])


def complete(ctx, entry, obs):
    return delivery.checks(ctx, entry, delivery.Reading(obs, 1, []), ["pilot", "a5-check"])


class ProjectionRoles(unittest.TestCase):
    def reject(self, ctx, entry, obs):
        for check in (checkpoint, complete):
            with self.subTest(check=check.__name__), self.assertRaises(ValueError):
                check(ctx, entry, obs)

    def test_public_role_inventory(self):
        # Read only the public slot and role maps. The observation and stamp are synthetic.
        import importlib
        import b1_coverage as coverage
        import b1_resolver as resolver
        _, matrix, panel = coverage.policies()
        slots, _ = coverage.inventory(matrix, panel, [])
        counts = {}
        for row, protocol in cp.PROJECTION_PROTOCOLS.items():
            reader = resolver.HANDLERS[row][1]
            self.assertEqual(cp.PROJECTION_READERS[reader], row)
            module = importlib.import_module(reader.split(".")[0])
            adapter = getattr(module.check, "__self__", module)
            counts[row] = 0
            for owner, slot in slots.items():
                if (slot["row"], slot["protocol"]) != (row, protocol):
                    continue
                counts[row] += 1
                entry = dict(owner=owner, keys=[owner], handler=row, reader=reader)
                stamp = dict(sha256=key(["synthetic",owner]))
                result = dict(status=row+"-projection", acceptance=False, newBodyCredits=0, missingRoles=[],
                              observation=stamp["sha256"], slot=slot, observed={"synthetic":True},
                              controls=adapter.controls(slot), endpoints=adapter.endpoints(slot))
                obs = cp.Checked(owner,stamp,reader,result,[cp.projection_child(slot)])
                ctx = SimpleNamespace(slots=slots, outer=dict(stamps={owner:stamp}))
                with self.subTest(owner=owner, row=row):
                    self.assertEqual(checkpoint(ctx,entry,obs), complete(ctx,entry,obs))
        self.assertTrue(all(counts.values()))
        self.assertEqual((len(counts),sum(counts.values())), (38,244))

    def test_handoff(self):
        for row, protocol in (("loop-cleanup","compare"), ("controls","single"),
                              ("record-change","ordered"), ("transport","compare")):
            with self.subTest(row=row):
                ctx, entry, obs = fixture(row, protocol)
                self.assertEqual(obs.children, [cp.projection_child(ctx.slots[obs.owner])])
                bound = checkpoint(ctx, entry, obs)
                self.assertEqual(bound, complete(ctx, entry, obs))
                child = bound[obs.owner]
                self.assertEqual(child["evidence"], key([["observed"], obs.result["observed"]]))
                self.assertEqual(child["replay"][1], ["link",key([["endpoints","link"],["Trial.close","Trial.safe"]])])
                self.assertNotEqual(child["controls"][0][1], child["controls"][1][1])

    def test_metadata_is_not_evidence(self):
        for path in (["slot","case"], ["observation"], ["observed","checks",0], ["prices"], ["controls"]):
            ctx, entry, obs = fixture()
            obs.children[0]["evidence"] = path
            self.reject(ctx, entry, obs)
        ctx, entry, obs = fixture()
        for field in ("controls", "replay"):
            for ref in obs.children[0][field]:
                ref[1] = ["slot","case"]
        self.reject(ctx, entry, obs)

    def test_swapped_endpoints_and_shared_controls(self):
        for field in ("replay", "controls"):
            ctx, entry, obs = fixture()
            a, b = obs.children[0][field]
            a[1], b[1] = b[1], a[1]
            self.reject(ctx, entry, obs)
        for path in (["controls","proof:unpaid"], ["endpoints","link",0], ["endpoints","operation"]):
            ctx, entry, obs = fixture()
            obs.children[0]["replay"][1][1] = path
            self.reject(ctx, entry, obs)

    def test_omitted_or_extra_role(self):
        for field in ("controls", "replay"):
            ctx, entry, obs = fixture()
            obs.children[0][field].pop()
            self.reject(ctx, entry, obs)
            obs.children[0]["disposition"] = "partial"
            self.reject(ctx, entry, obs)
        for field in ("controls", "endpoints"):
            ctx, entry, obs = fixture()
            obs.result[field]["extra"] = "Trial.extra"
            self.reject(ctx, entry, obs)
            del obs.result[field]["extra"]
            obs.result[field].popitem()
            self.reject(ctx, entry, obs)

    def test_wrong_result(self):
        for field, value in (("status","other-projection"), ("slot",None), ("observation",key("other")),
                             ("missingRoles",["link"]), ("acceptance",True), ("newBodyCredits",1),
                             ("observed",{}), ("observed","ok")):
            ctx, entry, obs = fixture()
            obs.result[field] = value
            self.reject(ctx, entry, obs)
        for value in (True, [], [" "], [{"label":"Trial.op"}], {"proof":"Trial.op"}):
            ctx, entry, obs = fixture()
            obs.result["endpoints"]["operation"] = value
            self.reject(ctx, entry, obs)

    def test_cannot_select_another_contract(self):
        ctx, entry, obs = fixture()
        for reader in ("b1_match.check", "unrelated.check"):
            entry["reader"] = reader
            other = cp.Checked(obs.owner, obs.stamp, reader, obs.result, obs.children)
            self.reject(ctx, entry, other)
        self.reject(*fixture("loop-cleanup","paired"))

    def test_wrong_sibling_and_multiple_slots(self):
        ctx, entry, obs = fixture()
        obs.result["slot"]["case"] = "another case"
        self.reject(ctx, entry, obs)
        ctx, entry, obs = fixture()
        extra = "slot/"+key("other")
        entry["keys"].append(extra)
        ctx.slots[extra] = dict(ctx.slots[obs.owner], slot=key("other"))
        obs.children.append(cp.projection_child(ctx.slots[extra]))
        self.reject(ctx, entry, obs)

    def test_unsupported_reader_keeps_its_own_contract(self):
        ctx, entry, obs = fixture("synthetic")
        obs.result["external"] = ["other report"]
        obs.children[0]["evidence"] = ["external",0]
        self.assertEqual(checkpoint(ctx, entry, obs), complete(ctx, entry, obs))
        obs.children[0]["disposition"] = "partial"
        obs.children[0]["controls"].clear()
        self.assertEqual(complete(ctx, entry, obs)[obs.owner]["status"], "partial")


if __name__ == "__main__":
    unittest.main()
