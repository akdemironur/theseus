"""Rebind reset to each public header with an empty noexcept destructor."""
import b1_changes as c
import b1_reset as narrow
import b1_versions as versions
import b1_wide as wide


EDIT = "change-destructor-or-exception"
PINS = {
    ("independent", EDIT): "bb6c246081b588cd21223815d44148052b70db4c6b65263a51f22e1ffff31b11",
    ("chronological", EDIT): "7c1e75676bcf0927a139f31f0257587fe5576cd1cf944c5dc4a29c6deae2f5bd",
    ("chronological", "transitive-include"): "495a6501b12bd22639343b0a49b4cae56ede5b9342dd3b63563a248211feafb0",
    ("chronological", "valid-substitute"): "ca872d29597a26bddac57bf9f24bcaba3efd0c2b9464cc5ac2b8d485b3c6f28f",
    ("chronological", "broken-substitute"): "597a01c0d3e0f4379379df5aada50853dc7f83affe65948a4a21b9b0c32ea82e",
}
COMMON = {
    "IdleBody": "Idle.emptyBody Idle.resume Idle.live",
    "IdleNarrow": "Idle.localOnly Idle.destroy Idle.narrow Idle.retained Idle.changedOutput",
    "IdleWide": "Wide.idleDestroy Wide.Checked.idle Wide.retained Wide.changedOutput",
    "IdleChallenge": "Idle.stale Idle.small Idle.large",
}


def profile(files, item):
    c.same(c.key(files), wide.BASE, "original headers")
    c.need(type(item) is dict and type(item.get("edits")) is list and item["edits"] and
           all(type(e) is str for e in item["edits"]) and type(item.get("history")) is str,
           "missing B edit history")
    pair = item["history"], item["edits"][-1]
    c.need(pair in PINS, "expected a version with changed destruction")
    c.same(item, versions.selected(files, "B", *pair), "current reset input")
    unit = item["translations"][0]
    c.paths(unit, item["files"])
    c.need(unit["source"] == wide.OWNER and unit["module"] == "InvB" and EDIT in item["edits"]
           and item["wide"] is item["savedLocal"], "unreviewed B destruction input")
    return unit, pair


def translation(files, item, native):
    unit, pair = profile(files, item)
    c.need(type(native) is str, "expected imported InvB source")
    receipt = c.native_text(unit, native, item["files"])
    c.same(receipt["source"], PINS[pair], "current destructor translation")
    return receipt


def before(source, anchor):
    c.need(source.count(anchor) == 1, "ambiguous source cut")
    return source.split(anchor)[0]


def omit(source, start, end, gap=""):
    prefix = before(source, start)
    c.need(source.count(end) == 1 and source.index(end) > len(prefix), "invalid end of source cut")
    return prefix + gap + source[source.index(end):]


def one():
    start = before(narrow.INTRO, "#print axioms selected")
    start = start.replace("TAIL", "direct").replace("CHARGE", "2")
    bind = before(narrow.BINDERS, "#print axioms binders")
    return (start + bind.replace("ASK", "[[0,0,1,0,0]]").replace("WANT", "[binding]"))


def two():
    start = before(wide.PARENT, "theorem parent (a : Args)")
    start = start.replace("SUFFIX", wide.SAVED).replace("PATH", ",[0,1,0]").replace(
        "SAVED", ',⟨"d6",.ptr .int,false⟩')
    start = omit(start, "def edge :=", "def probe :", "\n")
    start = start.replace("dtor.fn = destructor edge operand", "dtor.fn = Idle.action")
    start = omit(start, "theorem drop :", "def localRead :")
    return start + """
theorem replacementRule (a : Args) (sup : inputs a) :
    Checked.Nonempty a Pair.invB 3 :=
  selected.savedTailRule a sup
"""


def components(is_wide):
    if is_wide:
        return ("Wide", "Wide.Ready", "Site", "Wide.idleOutput", "8",
                "src.idle", "Wide.retained", "Wide.Client.store Wide.Client.site.loc", "large")
    return ("Relocated", "OwnerDestroy.Ready", "Unique.Site", "Idle.output", "7",
            "Idle.narrow src", "Idle.retained", "Idle.store Idle.site.loc", "small")


def source(is_wide):
    scope, ready, site, output, cost, path, keep, actual, demo = components(is_wide)
    start = two() if is_wide else one()
    return "import IdleChallenge\n" + start + f"""
theorem current : Idle.Selected Pair.invB := by
  have body : dtor.fn = Idle.action := rfl
  unfold Idle.Selected
  rw [← body]
  exact dtor.found

theorem rejected (a : Replay.Args) :
    ¬ Plan.Matches (Replay.world a Pair.invB) (Replay.prior a) :=
  Idle.stale current a

theorem effect {{m : Memory}} {{s : {site}}} {{j : Nat}} (h : {ready} m s (some j))
    {{i : Info}} {{order : List Nat}} {{stack vs : Stack}} {{k : Code}}
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + {cost} ≤ 2^31) :
    ∃ out, Segment Pair.invB (.live (.invoke i reset.key order :: k) stack m)
        (.live k (.unit :: vs) out) (Replay.word m) ∧
      out.blocks.size = m.blocks.size + {cost} ∧ Unique.Target out (some j) ∧
      ∀ fee writes, ¬Unique.Post m out fee writes (some j) := by
  have src := selected
  refine ⟨{output} m s (some j),{path} current h args ordinary room,?_,({keep} h).1,?_⟩
  · simp [{output},{"set" if is_wide else "Unique.set"},put,Method.padded,Object.holes_size]
  · exact fun _ _ bad => ({keep} h).2 (bad.freed j rfl)

theorem witness : Idle.Witness Pair.invB {actual} {cost} :=
  Idle.{demo} selected current

end OwnerReset.{scope}.Now
"""


def roster(is_wide):
    ns = "OwnerReset." + components(is_wide)[0] + ".Now."
    names = ("fields oldLayout " if is_wide else "") + "selected binders current replacementRule rejected effect witness"
    return [ns + x for x in names.split()]


def audit(is_wide):
    scope, _, _, _, _, _, kept, _, demo = components(is_wide)
    path = ("Wide.Checked.idle,``Wide.Checked.pending,``Wide.idleDestroy,``TwoFields.teardown" if is_wide else
            "Idle.narrow,``Relocated.Checked.pending,``Idle.destroy,``Idle.localOnly,``OneField.teardown")
    tail = "Wide.Checked.savedTailRule" if is_wide else "Relocated.Checked.directTailRule"
    return f"""import IdleParent
import tests.framework.AuditModules

namespace OwnerReset
open Lean Theseus.Tests Theseus.Library {scope}
set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Replay.parent,``Nested.body,``Nested.teardown,``Wide.destroy,``Wide.body,
    ``Wide.Checked.nullArm,``Relocated.Checked.nullArm]
  checkModules env [`IdleBody,`IdleNarrow,`IdleWide,`IdleChallenge,`InvB,`IdleParent]
    blocked [``Now.binders,``Now.probe,``Now.effect,``Now.rejected,``Now.witness]
  checkPass env [``Now.effect] (blocked ++ [``Now.replacementRule,``Now.witness])
    [``Pair.invB,``Now.current,``Now.selected,``Now.exactBody,``{path},
     ``Idle.emptyBody,``Idle.resume,``{kept},``Idle.live]
  checkPass env [``Now.witness] (blocked ++ [``Now.replacementRule,``Now.effect])
    [``Pair.invB,``Now.current,``Now.selected,``Idle.{demo},``{path},``{kept}]
  checkPass env [``Now.rejected] (blocked ++ [``Now.effect,``Now.witness])
    [``Now.current,``Idle.stale,``Replay.destructor,``Theseus.Framework.Binding.Holds.first]
  checkPass env [``Now.replacementRule] (blocked ++ [``Now.current,``Idle.emptyBody])
    [``Now.selected,``{tail}]
end OwnerReset
"""


def material(files, item):
    unit, _ = profile(files, item)
    flag = item["wide"]
    parent = source(flag) + "".join("#print axioms " + t + "\n" for t in roster(flag))
    return unit, {"IdleParent.lean": parent, "IdleAudit.lean": audit(flag)}


def observe(files, item, native, proofs, logs):
    receipt = translation(files, item, native)
    _, expected = material(files, item)
    c.same(proofs, expected, "empty destructor proofs")
    names = roster(item["wide"])
    c.same(logs, {"IdleParent": "".join(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                                       for t in names), "IdleAudit": ""}, "destructor root and dependency reports")
    return dict(translation=receipt, roots=names, replacement=3 if item["savedLocal"] else 2,
                nullCost=8 if item["wide"] else 7, result="retained-target", prior="rejected")
