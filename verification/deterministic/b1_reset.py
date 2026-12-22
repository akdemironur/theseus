"""Lean proofs of one-field reset versions. Sole public input is one B version."""
from hashlib import sha256
import b1_changes as changes
import b1_versions as versions


KEYS = ("rename-binder", "move-site", "add-local-and-charge")
OWNER = "examples/deterministic/b/owner.hpp"


def material(files, item, previous=None):
    """Bind all six inputs. The moved chronological provider occupies the prior namespace."""
    edits = profile(item)
    actual = versions.selected(files, "B", item["history"], edits[-1])
    changes.same(item, actual, "public B input")
    if edits == KEYS:
        expected = versions.selected(files, "B", "chronological", "move-site")
        changes.same(previous, expected, "required immediate predecessor")
    elif previous is not None:
        raise ValueError("unexpected predecessor")
    if edits == KEYS[:2]:
        unit, proofs = before(actual)
    else:
        unit, proofs = actual["translations"][0], sources(actual)
    if edits == KEYS:
        proofs.update(adjacent(previous, actual))
    proofs.update(audit(actual))
    return unit, proofs


def translation(files, item, text, previous=None):
    """Check the provenance envelope and hash the submitted term. This is not a native replay."""
    unit, _ = material(files, item, previous)
    if unit["module"] == "InvPrevious":
        return changes.translation_envelope(unit, text, item["files"], "Pair.previous")
    return changes.native_text(unit, text, item["files"])


def reports(item):
    edits = profile(item)
    past = edits == KEYS[:2]
    ns = "Past" if past else "Now"
    exports = ["selected", "replacementRule", "binders"]
    if past:
        exports.append("origin")
    if item["savedLocal"]:
        exports.append("undercharged")
    exports.append("parent")
    if "rename-binder" in edits:
        exports.append("staleInitializer")
    if "move-site" in edits:
        exports.append("staleGuard")
    if edits == ("add-local-and-charge",):
        exports.extend(["matchesPrior", "retained"])
    roster = {"InvPreviousReset" if past else "InvReset": [ns + "." + n for n in exports]}
    if edits == KEYS:
        roster["InvAdjacent"] = ["Adjacent." + n for n in ("distinctFull", "matching", "restore", "parent")]
    roster["InvResetAudit"] = []
    return {m: ["OwnerReset.Relocated." + n for n in names] for m, names in roster.items()}


def output(item, module, text):
    roster = reports(item)
    changes.need(module in roster, "unknown reset consumer")
    expected = "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for n in roster[module])
    changes.same(text, expected, "reset axiom output")
    return roster[module]


def profile(item):
    changes = tuple(item["edits"])
    history = item["history"]
    if not changes or item["case"] != "edit-b" or history not in ("chronological", "independent"):
        raise ValueError("expected nonempty B version")
    if changes[-1] not in KEYS or changes != ((changes[-1],) if history=="independent" else KEYS[:len(changes)]):
        raise ValueError("unrecognized B history")
    if item["wide"] or "change-layout" in changes:
        raise ValueError("wide receiver needs new physical proof")
    if item["savedLocal"] is not ("add-local-and-charge" in changes):
        raise ValueError("stale charge")
    header = item["files"][OWNER]
    native = item["translations"][0]
    if native != dict(module="InvB", program="Pair.invB", source=OWNER, roots=[OWNER.rsplit("/",1)[0]],
                      library=True, declarations=True, order=[OWNER], probes=[],
                      digests={OWNER:sha256(header.encode()).hexdigest()}):
        raise ValueError("unbound standalone B translation")
    for snippet, when in (("int* start", "rename-binder"), ("\n\n  void reset(", "move-site"),
                          ("int* retired", "add-local-and-charge"), ("~OwnerCell() noexcept {}", "change-destructor-or-exception"),
                          ("int tag;", "change-layout")):
        if header.count(snippet) != int(when in changes):
            raise ValueError("profile disagrees with source for "+when)
    return changes


def sources(item):
    changes = profile(item)
    saved = "add-local-and-charge" in changes
    header = INTRO.replace("TAIL", "saved" if saved else "direct").replace("CHARGE", "3" if saved else "2")
    form = BINDERS.replace("ASK", "[[0,0,1,0,0],[0,1,0]]" if saved else "[[0,0,1,0,0]]")
    form = form.replace("WANT", '[binding,⟨"d5",.ptr .int,false⟩]' if saved else "[binding]")
    proofs = [header, form, EXTRA if saved else ""]
    charge = "3" if saved else "2"
    proofs.append(REBUILD.replace("CHARGE", charge))
    if "rename-binder" in changes:
        proofs.append(RENAMED)
    if "move-site" in changes:
        proofs.append(MOVED)
    if not {"rename-binder","move-site"}.intersection(changes):
        proofs.append(RETAINED.replace("CHARGE", charge))
    proofs.append("end OwnerReset.Relocated.Now\n")
    modules={"InvReset.lean":"\n".join(block for block in proofs if block)}
    return modules

INTRO = '''import InvB
import ResetPrefix
import BindingRead

namespace OwnerReset.Relocated.Now
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework (Occurrence select)
open Theseus.Framework.Revalidate

def op := cpp_select% (select Pair.invB_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def ctor := cpp_select% (select Pair.invB_declarations (.constructor "OwnerCell")
  (some "void (int *) noexcept"))
def dtor := cpp_select% (select Pair.invB_declarations (.destructor "OwnerCell")
  (some "void () noexcept"))

def locs := labels op.fn ctor.fn
def rest := TAILSuffix op.fn
def probe : Occurrence.At Pair.invB ⟨``Pair.invB,[0,0,0]⟩ reset.key reset.signature 4
    (.expr locs.test) := ⟨op,rfl,rfl,rfl,rfl⟩

theorem exactBody :
    op.fn = locs.operation rest ∧ ctor.fn = locs.create ∧ Source.remaining op.fn = rest ∧
    dtor.key = dropB.call.key ∧ Pair.invB.funcs[1]? = some dtor.fn ∧
    Pair.invB.funcs[0]? = some ctor.fn ∧ ctor.key = adopt.key :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selected : Relocated.Checked Pair.invB locs rest := by
  refine ⟨?_,?_,rfl⟩
  · rw [← exactBody.1]
    exact op.found
  · rw [← exactBody.2.1]
    exact ctor.found

theorem replacementRule (a : Replay.Args) (sup : Replay.inputs a) :
    Checked.Nonempty a Pair.invB CHARGE :=
  selected.TAILTailRule a sup

#print axioms selected
#print axioms replacementRule
'''

BINDERS = '''
def localRead : BindingRead.Request := ⟨op.key,4,ASK⟩
def wanted : BindingRead.View := ⟨op.fn.params,op.signature,WANT⟩

theorem binders : BindingRead.read Pair.invB localRead = some wanted ∧
    BindingRead.substitution Pair.invB localRead = wanted.substitution := by
  have actual : BindingRead.read Pair.invB localRead = some wanted := rfl
  exact ⟨actual,BindingRead.projected actual⟩

#print axioms binders
'''

EXTRA = '''
/-- The changed path cannot have the old postcondition, even though the
    maintained null case still needs exactly seven fresh slots. -/
theorem undercharged {m : Memory} {s : Unique.Site} {q : Unique.Point} {j : Nat}
    (h : Ready m s q) (incoming : Unique.Target m (some j)) (null : m.blocks[0]? = some none)
    (room : m.blocks.size + 3 ≤ 2^31) {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
    (args : gather order stack = ([.ptr s.loc,.ptr ⟨j,0⟩],vs)) (ordinary : Object.Ordinary k) :
    ∃ out, To Pair.invB (.live (.invoke i reset.key order :: k) stack m)
         (.live k (.unit :: vs) out) ∧ Unique.Post m out 3 (· = s.member) q ∧
         ¬ Unique.Post m out 2 (· = s.member) q := by
  have post := effect h (some j) 3
  refine ⟨_, selected.savedProgress h incoming null args ordinary room,post,?_⟩
  intro wrong
  have impossible := post.size.symm.trans wrong.size
  omega

#print axioms undercharged
'''

RENAMED = '''
/-- The constructor still has the same ABI. The selected initializer
    location changed and the call read is no longer identical. -/
theorem staleInitializer (a : Replay.Args) : ¬ Plan.Matches (Replay.world a Pair.invB) (Replay.prior a) := by
  intro now
  let get := fun x : Replay.plan.Inputs =>
    x.2.2.1.functions.head?.map (fun f => (atInfo f [0,0]).atLoc)
  have neq : (atInfo ctor.fn [0,0]).atLoc ≠ (atInfo adopt.fn [0,0]).atLoc := by decide
  have same := congrArg get now.reads
  change some (atInfo ctor.fn [0,0]).atLoc = some (atInfo adopt.fn [0,0]).atLoc at same
  exact neq (Option.some.inj same)

#print axioms staleInitializer
'''

MOVED = '''
def guardLoc : Option Focus → Option String
  | some ⟨_,_,_,.expr e⟩ => some e.info.atLoc
  | _ => none

theorem staleGuard (a : Replay.Args) : ¬ Plan.Matches (Replay.world a Pair.invB) (Replay.prior a) := by
  intro now
  let get := fun x : Replay.plan.Inputs => guardLoc x.2.2.2.1
  have neq : (atInfo op.fn [0,0,0]).atLoc ≠ (atInfo reset.fn [0,0,0]).atLoc := by decide
  have same := congrArg get now.reads
  change some (atInfo op.fn [0,0,0]).atLoc = some (atInfo reset.fn [0,0,0]).atLoc at same
  exact neq (Option.some.inj same)

#print axioms staleGuard
'''

REBUILD = '''
theorem destructor : dropB.In Pair.invB 0 1 := ⟨selected.layout,rfl,exactBody.2.2.2.2.1,⟨rfl,rfl⟩⟩

theorem parent (a : Replay.Args) (sup : Replay.inputs a) :
    Replay.Parent a Pair.invB CHARGE :=
  ⟨selected.nullArm destructor a sup, replacementRule a sup⟩

#print axioms parent
'''

RETAINED = '''
def source : Source.Selected Pair.invB rest :=
  ⟨Pair.invB_declarations,op,ctor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The null case does not read the sibling's private temporary. Check
    precisely this subproof's local binders against both imported programs. -/
def nullRead : BindingRead.Request := ⟨op.key,4,[[0,0,1,0,0]]⟩
def originalView : BindingRead.View := ⟨reset.fn.params,reset.signature,[binding]⟩

theorem matchesPrior (a : Replay.Args) : Plan.Matches (Replay.world a Pair.invB) (Replay.prior a) :=
  BindingRead.matches (show BindingRead.read Pair.b nullRead = some originalView from rfl)
    rfl rfl rfl rfl rfl

theorem retained (a : Replay.Args) (sup : Replay.inputs a) :
    Replay.Parent a Pair.invB CHARGE := by
  have now := matchesPrior a
  obtain ⟨_,_,restored⟩ := (checkedOrigin a).use now sup
  have after : Replay.Retained a (Replay.prior a).answer := restored
  exact ⟨after.apply source rfl rfl (Replay.destructor now),replacementRule a sup⟩

#print axioms matchesPrior
#print axioms retained
'''

def before(item):
    """Use in immediate predecessor root of the chronological add-local comparison."""
    if profile(item) != KEYS[:2] or item["history"] != "chronological":
        raise ValueError("expected previous chronological moved reset")
    unit = dict(item["translations"][0],module="InvPrevious",program="Pair.previous")
    src = sources(item)["InvReset.lean"]
    src=src.replace("import InvB","import InvPrevious").replace("Pair.invB","Pair.previous")
    src=src.replace("OwnerReset.Relocated.Now","OwnerReset.Relocated.Past")
    src=src[:src.index("theorem parent")] + PAST + src[src.index("theorem staleInitializer"):]
    return unit, {"InvPreviousReset.lean":src}


def adjacent(previous,current):
    """Checked receipt for only the adjacent sibling edit, keeping prior and current isolated."""
    before(previous)
    if profile(current)!=KEYS[:3] or current["history"]!="chronological":
        raise ValueError("expected chronological saved local")
    if not previous["input"] or previous["input"]!=current["predecessor"] or previous["input"]==current["input"]:
        raise ValueError("wrong immediate predecessor")
    old=previous["files"]
    original="    delete ptr;\n    ptr = replacement;"
    changed="    int* retired = ptr;\n    delete retired;\n    ptr = replacement;"
    if old[OWNER].count(original)!=1 or current["files"]!={**old,OWNER:old[OWNER].replace(original,changed)}:
        raise ValueError("expected only the saved replacement edit")
    return {"InvAdjacent.lean":ADJACENT}


PAST = '''
/-- The captured receipt comes from the moved definition. Its null-case
    evidence retains only the required cleanup, constructor, guard and body. -/
def receipt (a : Replay.Args) : Plan.Receipt Replay.Args Replay.plan :=
  let prior := Replay.world a Pair.previous
  ⟨a,prior.substitution,Replay.plan.capture prior,Replay.plan.resolve prior⟩

structure Delivered (a : Replay.Args) (ans : Replay.plan.Answer) : Prop where
  selected : ans.2.2.2.2.2 = some Replay.rule
  lookup : ans.1 = dropB.call
  owner : ans.2.1 = [dropB.record]
  adoptPtr : ans.2.2.1.functions = [locs.create]
  guard : ans.2.2.2.1 = some ⟨op.key,op.fn.params,op.signature,.expr locs.test⟩
  arm : ans.2.2.2.2.1 = some ⟨op.key,op.fn.params,op.signature,.stmt locs.branch⟩
  apply : ∀ {p : Program} {ss : List Stmt}, Relocated.Checked p locs ss →
    p.records[0]? = some dropB.record → p.funcs[1]? = some dropB.fn →
    Framework.Binding.Holds p ans.1 → Replay.Transfer a p none 7 (Replay.word a.m)

def law : Plan.Law Replay.Args Replay.plan := ⟨Replay.inputs,Delivered⟩

theorem origin (a : Replay.Args) :
    Plan.Checked law (Replay.world a Pair.previous) (receipt a) := by
  refine ⟨Replay.fixed _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,rfl⟩,?_⟩
  intro facts
  refine Delivered.mk rfl rfl rfl rfl rfl rfl ?_
  intro p ss src recordAt fnAt proof
  exact src.nullArm ⟨src.layout,recordAt,fnAt,proof⟩ a facts

theorem parent (a : Replay.Args) (sup : Replay.inputs a) : Replay.Parent a Pair.previous 2 := by
  have old : Delivered a (receipt a).answer := (origin a).proof sup
  exact ⟨old.apply selected destructor.recordAt destructor.fnAt destructor.binding,replacementRule a sup⟩

#print axioms origin
#print axioms parent

'''

ADJACENT = '''import InvPreviousReset
import InvReset

namespace OwnerReset.Relocated.Adjacent
open Theseus Theseus.Logic Theseus.Library OwnerDestroy
open Theseus.Framework
open Theseus.Framework.Revalidate

def nullRead : BindingRead.Request := ⟨reset.key,4,[[0,0,1,0,0]]⟩

theorem sameLocal : BindingRead.read Pair.invB nullRead = BindingRead.read Pair.previous nullRead :=
  rfl

/-- The earlier full request did not even have a declaration at the
    path of the newly introduced private pointer. -/
theorem distinctFull :
    BindingRead.read Pair.invB Now.localRead = some Now.wanted ∧
    BindingRead.read Pair.previous Now.localRead = none ∧
    BindingRead.read Pair.previous Past.localRead = some Past.wanted ∧
    Past.wanted.locals.length = 1 ∧ Now.wanted.locals.length = 2 ∧
    Now.op.fn ≠ Past.op.fn := by
  refine ⟨Now.binders.1,rfl,Past.binders.1,rfl,rfl,?_⟩
  intro eq
  have bad := congrArg (fun f => (Source.remaining f).length) eq
  change 3 = 2 at bad
  cases bad

theorem matching (a : Replay.Args) :
    Plan.Matches (Replay.world a Pair.invB) (Past.receipt a) :=
  BindingRead.matches (show BindingRead.read Pair.previous nullRead = some Past.wanted
    from Past.binders.1) sameLocal rfl rfl rfl rfl

/-- Recover the selected constructor, owner and cleanup from matched
    reads. Require the actual current operation including the new suffix. -/
theorem restore (a : Replay.Args) (sup : Replay.inputs a) :
    Replay.plan.resolve (Replay.world a Pair.invB) = (Past.receipt a).answer ∧
    Replay.Transfer a Pair.invB none 7 (Replay.word a.m) := by
  have now := matching a
  obtain ⟨same,_,proof⟩ := (Past.origin a).use now sup
  have old : Past.Delivered a (Past.receipt a).answer := proof
  have owner : Pair.invB.records.filter (·.name == dropB.owner) = [dropB.record] :=
    (congrArg (fun x : Replay.plan.Inputs => x.2.1) now.reads).trans old.owner
  have exactCtor : Pair.invB.funcs.filter (·.name == adopt.key) = [Past.locs.create] :=
    (congrArg (fun x : Replay.plan.Inputs => x.2.2.1.functions) now.reads).trans old.adoptPtr
  have used : Binding.read Pair.invB dropB.call.key = (Past.receipt a).answer.1 :=
    congrArg Prod.fst now.reads
  have call : Binding.Holds Pair.invB (Past.receipt a).answer.1 :=
    ⟨congrArg Binding.Read.functions used,congrArg Binding.Read.constant used⟩
  have actual : Relocated.Checked Pair.invB Past.locs Now.rest :=
    ⟨Now.selected.lookupReset,by rw [← List.head?_filter,exactCtor]; rfl,owner⟩
  exact ⟨same,old.apply actual rfl Now.exactBody.2.2.2.2.1 call⟩

theorem parent (a : Replay.Args) (sup : Replay.inputs a) :
    Replay.Parent a Pair.invB 3 :=
  ⟨(restore a sup).2,Now.replacementRule a sup⟩

#print axioms distinctFull
#print axioms matching
#print axioms restore
#print axioms parent
end OwnerReset.Relocated.Adjacent
'''


def audit(item):
    """Separate consumers. Never import an audit into a proof module."""
    edits = profile(item)
    if edits == KEYS[:3]:
        main = "InvAdjacent"
        modules = ["InvB","InvReset","InvPrevious","InvPreviousReset","InvAdjacent"]
        checks = ACTIVE + ADJ_AUDIT
    elif edits == ("add-local-and-charge",):
        main = "InvReset"
        modules = ["InvB","InvReset"]
        checks = ACTIVE + ORIGINAL_AUDIT
    elif edits in (KEYS[:1], ("move-site",), KEYS[:2]):
        previous = edits == KEYS[:2]
        main = "InvPreviousReset" if previous else "InvReset"
        modules = ["InvPrevious" if previous else "InvB", main]
        ns = "Past" if previous else "Now"
        program = "Pair.previous" if previous else "Pair.invB"
        isolated = "``Past.origin," if previous else ""
        controls = ["staleInitializer" if key=="rename-binder" else "staleGuard" for key in edits]
        checks = f"""  checkPass env [``{ns}.parent]
    (blocked ++ [``Plan.Checked.use,``checkedOrigin,``Replace.capture,``Replace.newExit])
    [{isolated}``{program},``{ns}.selected,``{ns}.replacementRule,``Relocated.Checked.nullArm,
     ``Relocated.Checked.pending,``Nested.body,``Nested.teardown,``Replace.liftReplacement,
     ``Relocated.Checked.directTailRule,``Replace.dropOld,``Replace.oldExit]
"""
        for target in controls:
            checks += f"""  checkPass env [``{ns}.{target}]
    (blocked ++ [``{ns}.parent,``{ns}.replacementRule]) [``{program},``Replay.prior,``Replay.world]
"""
    else:
        raise ValueError("no audit route for version")
    header = f"""import {main}
import tests.framework.AuditModules
open Lean Theseus.Tests Theseus.Framework.Revalidate
open OwnerReset OwnerReset.Relocated

set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Replay.parent,``Pair.editB]
  checkModules env [{",".join(chr(96)+m for m in modules)}] blocked [``Now.selected,``Now.binders]
"""
    if main == "InvPreviousReset":
        header = header.replace("``Now.selected,``Now.binders","``Past.selected,``Past.binders")
    return {"InvResetAudit.lean":header+checks}


ACTIVE = '''  checkPass env [``Now.parent]
    (blocked ++ [`OwnerReset.Relocated.Past,`Pair.previous,``Plan.Checked.use,``checkedOrigin])
    [``Pair.invB,``Now.replacementRule,``Now.selected,``Relocated.Checked.nullArm,
     ``Relocated.Checked.pending,``Nested.body,``Nested.teardown,``Replace.liftReplacement,
     ``Replace.capture,``Replace.dropSaved,``Replace.newExit]
  checkPass env [``Now.undercharged] (blocked ++ [``Now.parent,``Now.replacementRule])
    [``Now.selected,``Relocated.Checked.savedProgress,``Replace.capture,``effect]
'''

ADJ_AUDIT = '''  checkPass env [``Past.parent]
    (blocked ++ [``Pair.invB,``Now.parent,``Plan.Checked.use])
    [``Pair.previous,``Past.origin,``Past.selected,``Replace.dropOld,``Replace.oldExit]
  checkPass env [``Adjacent.parent]
    (blocked ++ [``Past.parent,``Now.parent,``checkedOrigin,``Replay.destructor])
    [``Pair.previous,``Pair.invB,``Adjacent.restore,``Adjacent.matching,``Past.origin,
     ``BindingRead.matches,``Plan.Checked.use,``Plan.Checked.revalidate,``Plan.coverage,
     ``Now.replacementRule,``Replace.capture,``Replace.dropSaved,``Nested.body,``Nested.teardown]
  checkPass env [``Adjacent.distinctFull] blocked [``Past.binders,``Now.binders]
'''

ORIGINAL_AUDIT = '''  checkPass env [``Now.retained] (blocked ++ [``Now.parent,`Pair.previous])
    [``Pair.b,``Pair.invB,``Now.matchesPrior,``BindingRead.matches,``checkedOrigin,
     ``Plan.Checked.use,``Plan.Checked.revalidate,``Plan.coverage,``Replay.destructor,
     ``Now.replacementRule,``Replace.capture,``Replace.dropSaved,``Nested.body]
'''
