"""Render the two reviewed OwnerCell layout changes. Data only, no runner."""
import b1_changes as changes
import b1_versions as versions


KEYS = ("rename-binder", "move-site", "add-local-and-charge", "change-layout")
OWNER = "examples/deterministic/b/owner.hpp"
BASE = "69f3593cff7f7a3386a765bc1345675b54159ad3ff500b0c326c3b0bfb7ef602"

# Canonical complete descriptor, native InvB.lean bytes, and canonical supplemental sources.
# The descriptor includes the predecessor, six header texts, flags and ancillary getter files.
PINS = {
    "independent": (
        "b3eb70810bc122d5e80b4675a5f84a7a3c5f54d0085040e2d69773a06f4a58fb",
        "e11e7905faaf2df3d736367dac2fa5b5452939fe6af93dbbf2e960a20f4a4012",
        "23c67ccd45340be07e5a12d32912d22f0da9fc51852960f90b4e17f6c1d56016"),
    "chronological": (
        "c408a27027f2d19c9d7011d096778400975ff2216ef87cf56c5039dfdb966b12",
        "10d6841dc2b0775ce53a054750737f0e90fdda1250e2e0eadde0e6cd6a417007",
        "560b44f31f54e562769c7de36f4c827bcd1bd14082ab9b534302bd41d95e21e0"),
}


def profile(item):
    changes.need(type(item) is dict and item.get("history") in tuple(PINS), "expected a B layout version")
    history = item["history"]
    changes.same(changes.key(item), PINS[history][0], "reviewed B layout descriptor")
    edits = KEYS if history == "chronological" else KEYS[-1:]
    changes.same(item["edits"], list(edits), "layout edit sequence")
    changes.need(item["case"] == "edit-b" and item["wide"] is True and
                 item["savedLocal"] is (history == "chronological"), "wrong layout or charge")
    return edits


def material(files, item):
    """Select the exact current layout. No predecessor proof enters this construction."""
    profile(item)
    changes.same(changes.key(files), BASE, "original six headers")
    actual = versions.selected(files, "B", item["history"], "change-layout")
    changes.same(item, actual, "public B layout input")
    unit = actual["translations"][0]
    changes.need(unit["source"] == OWNER and unit["module"] == "InvB" and
                 unit["library"] and unit["declarations"], "wrong standalone import")
    changes.paths(unit, actual["files"])
    proofs = sources(actual)
    changes.same(changes.key(proofs), PINS[item["history"]][2], "layout proof texts")
    return unit, proofs


def translation(files, item, text):
    """Bind the header, declarations, program and complete retained native bytes."""
    unit, _ = material(files, item)
    changes.need(type(text) is str, "expected native source text")
    receipt = changes.native_text(unit, text, item["files"])
    changes.same(receipt["source"], PINS[item["history"]][1], "reviewed native translation")
    return receipt


def reports(item):
    profile(item)
    stem = "OwnerReset.Wide.Now."
    return {
        "WideParent": [stem + n for n in ("exactBody", "binders", "oldLayout", "parent",
                                         "observe", "undercharged")],
        "WideExample": [stem + n for n in ("caller", "stale", "visible")],
        "WideAudit": [],
        "WideUse": [stem + "useCurrent"],
    }


def common_reports():
    """Import order and exact common roots, with the explicitly qualified Replace opening."""
    groups = {
        "WideModel": "effect tagPreserved ready",
        "WideFrame": "exchange liftReplacement",
        "WideClient": "Client.use Client.issued Client.both",
        "WideReplace": "Checked.directTailRule Checked.savedTailRule",
        "WideDestroy": "body teardown destroy",
        "WideInit": "",
        "WidePublish": "Init.launch Init.construct",
        "WideCall": "Checked.pending Checked.path Checked.nullArm Checked.oldCostRejected",
        "WideBoundary": "Supports.incompatible rebind",
    }
    return {m: ["OwnerReset.Wide." + n for n in roots.split()] for m, roots in groups.items()}


def _output(roster, module, text):
    changes.need(type(module) is str and module in roster, "unknown wide proof role")
    names = roster[module]
    expected = "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for n in names)
    changes.same(text, expected, "layout output for " + module)
    return names


def output(item, module, text):
    return _output(reports(item), module, text)


def common_output(module, text):
    return _output(common_reports(), module, text)


def observe(files, item, native, proofs, logs, consumer):
    """Require the three projections and the shared consumer, each on this header."""
    receipt = translation(files, item, native)
    changes.same(proofs, sources(item), "installed supplemental sources")
    consumer_pin = changes.digest(consumer.encode())
    changes.same(consumer_pin, "5fcf54a91347e556ee7b7134eea8640987f6849b831575f585d25d1abfe5bb1e",
                 "shared caller source")
    roles = list(reports(item))
    changes.need(type(logs) is dict and set(logs) == set(roles), "incomplete or extra layout outputs")
    names = {m: output(item, m, logs[m]) for m in roles}
    return dict(input=item["input"], translation=receipt, proofs=changes.key(proofs), consumer=consumer_pin, reports=names)


def sources(item):
    saved = profile(item) == KEYS
    charge = "3" if saved else "2"
    parent = PARENT.replace("SUFFIX", SAVED if saved else DIRECT)
    parent = parent.replace("PATH", ",[0,1,0]" if saved else "")
    parent = parent.replace("SAVED", ',⟨"d6",.ptr .int,false⟩' if saved else "")
    parent = parent.replace("ARM", "savedTail" if saved else "directTail").replace("COST", charge)
    good, bad = (SAVED_DEPS, DIRECT_DEPS) if saved else (DIRECT_DEPS, SAVED_DEPS)
    return {"WideParent.lean": parent,
            "WideExample.lean": EXAMPLE.replace("PAY", charge),
            "WideAudit.lean": AUDIT.replace("GOOD", good).replace("BAD", bad)}


DIRECT = """Checked.directTail (infoAt op.fn [0,1,0]) (label op.fn [0,1,0,0])
    (label op.fn [0,2,0]) (label op.fn [0,2,0,1])"""
SAVED = """Checked.savedTail (infoAt op.fn [0,2,0]) (label op.fn [0,1,0,0]) (label op.fn [0,2,0,0])
    (label op.fn [0,3,0]) (label op.fn [0,3,0,1])"""
DIRECT_DEPS = "``Wide.Checked.directTailRule,``Wide.Replace.dropOld,``Wide.Replace.oldExit"
SAVED_DEPS = "``Wide.Checked.savedTailRule,``Wide.Replace.capture,``Wide.Replace.dropSaved,``Wide.Replace.newExit"


PARENT = """import InvB
import WideCall
import BindingRead

namespace OwnerReset.Wide.Now
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open OwnerDestroy (dropB)
open Theseus.Framework (Occurrence select field)
open Theseus.Framework.Revalidate

def op := cpp_select% (select Pair.invB_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def ctor := cpp_select% (select Pair.invB_declarations (.constructor "OwnerCell")
  (some "void (int *) noexcept"))
def dtor := cpp_select% (select Pair.invB_declarations (.destructor "OwnerCell")
  (some "void () noexcept"))
def getter := cpp_select% (select Pair.invB_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def tagSlot := cpp_select% (field Pair.invB_declarations "OwnerCell" "tag")
def ptrSlot := cpp_select% (field Pair.invB_declarations "OwnerCell" "ptr")

def infoAt (f : Func) (path : List Nat) : Info :=
  match (Occurrence.Node.stmt f.body).atPath path with
  | some (.expr e) => e.info
  | _ => ⟨.void,.prvalue,""⟩

def label (f : Func) (path : List Nat) : String :=
  ((infoAt f path).atLoc.drop "examples/deterministic/b/owner.hpp:".length).toString

def locs : Labels :=
  ⟨label op.fn [0,0,0],label op.fn [0,0,0,1],label op.fn [0,0,1,0,0,0],
   label op.fn [0,0,1,0,0,0,0],label op.fn [0,0,1,1,0],label op.fn [0,0,1,1,0,1],
   label ctor.fn [0,0],label ctor.fn [1,0]⟩
def rest := SUFFIX
def edge := infoAt dtor.fn [0,0,0]
def operand := label dtor.fn [0,0,0,0]
def ret := Replace.read (label getter.fn [0,0,0])

def probe : Occurrence.At Pair.invB ⟨``Pair.invB,[0,0,0]⟩ reset.key reset.signature 4
    (.expr locs.test) := ⟨op,rfl,rfl,rfl,rfl⟩

theorem fields : tagSlot.layout.record = layout ∧ tagSlot.field = intField ∧ tagSlot.slot = 0 ∧
    ptrSlot.layout.record = layout ∧ ptrSlot.field = ptrField ∧ ptrSlot.slot = 1 ∧
    Pair.invB.records.filter (·.name == cls) = [layout] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exactBody :
    op.fn = locs.operation rest ∧ ctor.fn = locs.create ∧
    dtor.fn = destructor edge operand ∧
    dtor.key = dropB.call.key ∧ Pair.invB.funcs[1]? = some dtor.fn ∧
    Pair.invB.funcs[0]? = some ctor.fn ∧ ctor.key = adopt.key ∧
    Pair.invB.funcs[2]? = some getter.fn ∧ Pair.invB.funcs[4]? = some op.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selected : Wide.Checked Pair.invB locs rest := by
  refine ⟨?_,?_,fields.2.2.2.2.2.2⟩
  · rw [← exactBody.1]
    exact op.found
  · rw [← exactBody.2.1]
    exact ctor.found

theorem drop : Drop Pair.invB edge operand := by
  unfold Drop
  rw [← exactBody.2.2.1]
  exact dtor.found

def localRead : BindingRead.Request := ⟨op.key,4,[[0,0,1,0,0]PATH]⟩
def wanted : BindingRead.View := ⟨op.fn.params,op.signature,[bindingSAVED]⟩

theorem binders : BindingRead.read Pair.invB localRead = some wanted ∧
    BindingRead.substitution Pair.invB localRead = wanted.substitution := by
  have actual : BindingRead.read Pair.invB localRead = some wanted := rfl
  exact ⟨actual,BindingRead.projected actual⟩

theorem oldLayout :
    Pair.invB.records.filter (·.name == cls) ≠ [dropB.record] := by
  rw [fields.2.2.2.2.2.2]
  intro eq
  have short := congrArg (fun rs : List Record => (rs.map (·.fields.length))) eq
  change [2] = [1] at short
  cases short

theorem parent (a : Args) (sup : inputs a) : Parent a Pair.invB COST :=
  ⟨selected.nullArm drop a sup,selected.ARMRule a sup⟩

theorem observe {m : Memory} {s : Site} {q : Unique.Point} (h : Ready m s q) :
    Method.Observation Pair.invB m s.loc getter.key .none (Unique.ptr q) := by
  have key : Pair.invB.funcs.find? (·.name == getter.key) = some
      ⟨getter.key,[⟨"this",.ptr (.record cls),false⟩],.ptr .int,
       .seq [.block [.ret (some ret)]],true⟩ := getter.found
  have access := (direct h).inside (arg := .none) |>.member (id := ptrId)
    (f := ⟨ptrId,false,some s.field,8⟩) rfl rfl
  exact Method.observe (direct h) (.inl rfl) trivial (by rfl) key
    (eval_read (Eval.member ((direct h).self trivial) access) (Method.slot h.field) (Unique.ptr_readable q))

theorem undercharged {m : Memory} {s : Site} {q : Unique.Point}
    (h : Ready m s q) (room : m.blocks.size + 8 ≤ 2^31)
    {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs)) (ordinary : Object.Ordinary k) :
    ∃ out, Segment Pair.invB (.live (.invoke i reset.key order :: k) stack m)
       (.live k (.unit :: vs) out) (Replay.word m) ∧
       Unique.Post m out 8 (· = s.member) q ∧ ¬Unique.Post m out 7 (· = s.member) q :=
  selected.oldCostRejected drop h args ordinary room

#print axioms exactBody
#print axioms binders
#print axioms oldLayout
#print axioms parent
#print axioms observe
#print axioms undercharged
end OwnerReset.Wide.Now
"""

EXAMPLE = """import WideClient
import WideParent

namespace OwnerReset.Wide.Now
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed

theorem caller : Client.Both Pair.invB getter.key PAY :=
  Client.both parent observe

/-- Even keeping the identifier and passing the new pointer location cannot
    make the old one-field support describe this caller. -/
theorem stale : ¬OwnerDestroy.Supports Client.store ⟨Client.site.id,2,4⟩ (some 1) := by
  intro h
  let count := fun b : Option (Option Block) => (b.bind id).map fun c => c.fields.length
  have same := congrArg count h.header
  change some 2 = some 1 at same
  cases same

/-- The protected tag remains different from the retiring local's zero.
    Blocks other than the pointer or retired payload remain unchanged. -/
theorem visible {mid out : Memory} {cost : Nat}
    (effect : Unique.Post Client.store mid cost (· = Client.site.member) (some 1))
    (readback : out = Method.padded mid 1) :
    out.blocks[1]? = some none ∧ out.blocks[3]? = some (some Client.site.flag) ∧
    out.blocks[5]? = some (some (Client.allocation 17)) ∧ out.blocks.size = 6 + cost + 1 := by
  subst out
  have sz : mid.blocks.size = 6+cost := effect.size
  exact ⟨(Object.holes_at (by omega) 1).trans (effect.freed 1 rfl),
    (Object.holes_at (by omega) 1).trans (effect.other 3 (by decide) (by decide) (by decide)),
    (Object.holes_at (by omega) 1).trans (effect.other 5 (by decide) (by decide) (by decide)),
    by simp [Method.padded,Object.holes_size,sz]⟩

#print axioms caller
#print axioms stale
#print axioms visible
end OwnerReset.Wide.Now
"""

AUDIT = """import WideExample
import tests.framework.AuditModules

namespace OwnerReset.Wide
open Lean Theseus.Tests Theseus.Library
set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``Replay.parent,``Pair.editB,``OwnerReset.Nested.teardown,
    ``OwnerReset.Replace.liftReplacement,``OwnerDestroy.destroyRule,``OwnerReset.construct]
  checkModules env [`WideModel,`WideFrame,`WideClient,`WideReplace,`WideDestroy,`WideInit,
    `WidePublish,`WideCall,`InvB,`WideParent,`WideExample] blocked
    [``Now.fields,``Now.binders,``Now.oldLayout,``Now.stale,``Now.visible,``Wide.Init.shape]
  checkModules env [`WideClient] (blocked ++ [``Pair.invB,`Now,``Wide.destroy,
      ``Wide.liftReplacement,``Wide.Checked.nullArm]) [``Client.use,``Theseus.Logic.Indexed.issue_checked]
  checkPass env [``Now.parent] (blocked ++ [``Now.caller,``Now.observe,``Now.undercharged,BAD])
    [``Pair.invB,``Now.selected,``Now.exactBody,``Now.fields,``Now.drop,
     ``Wide.Checked.path,``Wide.Checked.nullArm,``Wide.Checked.pending,``Wide.Checked.writeField,
     ``Wide.Init.construct,``Wide.Init.beginRecord,``Wide.Init.storeTag,
     ``Wide.Init.storePtr,``Wide.Init.publish,``Wide.destroy,``Method.Direct.destroy,
     ``Wide.body,``TwoFields.teardown,``Wide.expire,``Wide.finish,``Wide.separate,
     ``Wide.exchange,``Wide.liftReplacement,``Wide.tagPreserved,GOOD]
  checkPass env [``Now.undercharged] (blocked ++ [``Now.parent,``Now.observe])
    [``Wide.Checked.oldCostRejected,``Wide.Checked.path,``Wide.effect]
  checkPass env [``Now.caller] (blocked ++ [``Now.stale,``Now.visible,``Now.undercharged])
    [``Now.parent,``Now.observe,``Method.observe,``Client.use,``Client.both,``Client.issued,
     ``Client.supported,``Theseus.Logic.Indexed.heap.transport,``Theseus.Logic.Indexed.issue_checked]
end OwnerReset.Wide
"""
