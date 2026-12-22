"""Signed pointer and Position parent obligations for current A translations.

Both contracts use the same checked provider. The role controls select the
expected observations. Lean checks the full function and its operations.
"""
RAW = '''import InvA
import CountRuns

/-! Bind the current signed-pointer specialization to a two-slot proof.
    Reuse the formal names only under exact equality with this entire current
    definition. All source labels come from the current import. -/
namespace Theseus.Tests.InvCount
open Framework Framework.Algorithm Framework.Algorithm.Count
open Library Logic Logic.Indexed Logic.Iter

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def raw := cpp_select% (select Pair.invA_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))

def objectCall := cpp_select% (select Pair.invA_declarations (.free "hit_count")
  (some "int (bounded::Position<int> &, const bounded::Position<int> &, int)"))

def cmp := cpp_select% (select Pair.invA_declarations
  (.method "bounded::Position<int>" "operator!=") (some "bool (const Position<int> &) const"))

def access := cpp_select% (select Pair.invA_declarations (.method "bounded::Position<int>" "operator*"))
def advance := cpp_select% (select Pair.invA_declarations (.method "bounded::Position<int>" "operator++"))

def positions := cpp_select% (CountSelection.positions .raw raw.fn objectCall.fn access.fn advance.fn cmp.fn)
def d : Dict := {CountSelection.dict .signed .raw with sites := positions}

def expression (f : Func) (path : List Nat) : Expr :=
  match (Occurrence.Node.stmt f.body).atPath path with
  | some (.expr x) => x
  | _ => .lit (Dict.info "" .void) 0

def update := expression raw.fn [1,1,0,1,0,0]

def operation : Occurrence.At Pair.invA ⟨``Pair.invA,[1,1,0,1,0,0]⟩ d.name raw.signature 9
    (.expr update) := ⟨raw,rfl,rfl,rfl,rfl⟩

theorem exactBody : raw.fn = d.fn ∧
    raw.fn.params = (CountSelection.selected .signed .raw).fn.params ∧
    Pair.invA.funcs.filter (·.name == d.name) = [raw.fn] :=
  ⟨rfl,rfl,rfl⟩

theorem checked : Accepted Pair.invA d := by
  refine ⟨⟨rfl,?_,?_,by decide,?_,?_⟩,by decide,by decide⟩
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro b hb
    have : b = ([0,0],d.counter) := List.mem_singleton.mp hb
    subst b
    exact ⟨_,rfl⟩
  · intro h hh
    change h ∈ [⟨.initialize,[0,0,0],d.zero,0⟩,d.testHole,d.accessHole,
      d.compareHole,d.updateHole,d.advanceHole,d.resultHole] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem contract : Spec Pair.invA d := checked.implementation

open CountRuns in
theorem client (e : Example) {γ : Iris.GName} {k : Code} {vs : Stack} (phase : Object.Ordinary k) :
    call γ Pair.invA (range d e) (memory d e) (data d e) k vs :=
  contract.count _ _ (input _ _) phase

open CountRuns in
def initial (dict : Dict) (e : Example) :=
  let w := range dict e
  State.live [.invoke (Dict.info dict.sites.result .int) dict.name [0,1,2]]
    [.num w.key,.loc w.stop.loc,.loc w.it.loc] (memory dict e)

open CountRuns in
def Observed (dict : Dict) (e : Example) : Prop :=
  ∃ out, Changes (memory dict e) out (cost dict.mode e) (· = 2) ∧
    To Pair.invA (initial dict e) (.live [] [.num (answer e)] out) ∧
    RollbackTrace.Walk Pair.invA .all (initial dict e) [] (.live [] [.num (answer e)] out)

open CountRuns in
theorem observed {dict : Dict} (ok : Accepted Pair.invA dict) (e : Example) :
    Observed dict e := by
  let w := range dict e
  obtain ⟨mid,finish,path⟩ := ok.provider.invoke (info := Dict.info dict.sites.result .int)
    (order := [0,1,2]) (k := []) (vs := [])
    (stack := [.num w.key,.loc w.stop.loc,.loc w.it.loc]) ok (prepared dict e)
    (input dict e).small (input dict e).room (fun _ _ => rfl) rfl
  have count : (data dict e).count (range dict e).key = answer e := by
    cases e <;> simp only [range,data] <;> cases dict.kind <;> rfl
  have bill : dict.slots (data dict e).length = cost dict.mode e := by
    unfold Dict.slots Dict.charge
    cases e <;> cases dict.mode <;> rfl
  rw [count,bill] at path
  have ch := finish.change.trans (Changes.holes mid (cost dict.mode e) _)
  rw [Nat.zero_add] at ch
  exact ⟨_,ch,path,LifetimeComposition.progress path⟩

theorem witness (e : CountRuns.Example) : Observed d e := observed checked e

#print axioms operation
#print axioms exactBody
#print axioms checked
#print axioms contract
#print axioms client
#print axioms witness
end Theseus.Tests.InvCount'''

GOOD = '''import InvCount
import Theseus.Framework.Revalidate
namespace Theseus.Tests.InvCount.ObjectProof
open Framework Framework.Algorithm Framework.Algorithm.Count Framework.Revalidate
open Library Logic Logic.Indexed CountRuns
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def sites := cpp_select% (CountSelection.positions .object objectCall.fn objectCall.fn access.fn advance.fn cmp.fn)
def current : Dict := {CountSelection.dict .signed .object with sites := sites}

theorem accepted : Accepted Pair.invA current := by
  refine ⟨⟨rfl,?_,?_,by decide,?_,?_⟩,by decide,by decide⟩
  · intro f hf
    change f ∈ [current.deref,current.increment,current.unequal] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> rfl
  · intro r hr
    have : r = current.layout := List.mem_singleton.mp hr
    subst r
    rfl
  · intro b hb
    have : b = ([0,0],current.counter) := List.mem_singleton.mp hb
    subst b
    exact ⟨_,rfl⟩
  · intro h hh
    change h ∈ [⟨.initialize,[0,0,0],current.zero,0⟩,current.testHole,current.accessHole,
      current.compareHole,current.updateHole,current.advanceHole,current.resultHole] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem contract : Spec Pair.invA current := accepted.implementation

theorem client (e : Example) {γ : Iris.GName} {k : Code} {vs : Stack} (phase : Object.Ordinary k) :
    call γ Pair.invA (range current e) (memory current e) (data current e) k vs :=
  contract.count _ _ (input _ _) phase

theorem binding : objectCall.key = current.name ∧ objectCall.fn = current.fn ∧
    Pair.invA.funcs[11]? = some objectCall.fn := ⟨rfl,rfl,rfl⟩

theorem witness (e : Example) : Observed current e := observed accepted e

def shape : Plan := .both (.site objectCall.key 11 [1,0]) (.call current.neq)
def world (p : Program) : World Unit := ⟨p,⟨[],[],0⟩,(),[]⟩
def prior : Plan.Receipt Unit shape :=
  ⟨(),[],shape.capture (world Pair.a),shape.resolve (world Pair.a)⟩
def original := (CountSelection.selected .signed .object).fn

BODY
TRACE

#print axioms accepted
#print axioms contract
#print axioms client
#print axioms binding
#print axioms witness
#print axioms changed
#print axioms guardTrace
end Theseus.Tests.InvCount.ObjectProof'''

SAME = '''
/-- Here the caller declaration and guard read both survive unchanged. -/
theorem hidden :
    objectCall.fn = (CountSelection.selected .signed .object).fn ∧
    (plan.capture (world Pair.invA)).1 = prior.inputs.1 ∧
    (plan.capture (world Pair.invA)).1 ≠ none ∧
    ¬ Plan.Matches (world Pair.invA) prior := by
  refine ⟨rfl,rfl,?_,stale.2.2.2.2.2.2⟩
  intro h
  cases h

#print axioms hidden'''

BROKEN = '''import InvCount
import CountPaths
import Theseus.Framework.Revalidate

namespace Theseus.Tests.InvCount.Broken
open Framework Framework.Algorithm Framework.Algorithm.Count Framework.Revalidate
open Library Logic Logic.Indexed CountRuns Silent

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def obj := CountSelection.dict .signed .object
def entry : State :=
  let w := range obj .duplicate
  .live [.invoke (Dict.info (expression objectCall.fn [2,0]).info.atLoc .int) objectCall.key [0,1,2]]
    [.num w.key,.loc w.stop.loc,.loc w.it.loc] (memory obj .duplicate)
def exitState : State := .live [] [.num 0] (Method.padded (memory obj .duplicate) 3)

def joinChoice := (straight Pair.invA 18 entry).getD entry

theorem returned : To Pair.invA entry exitState :=
  (sound (n := 18) (t := joinChoice) rfl).trans
    (diamond (a := 32) (b := 32) rfl rfl)

/-- The receiver and sentinel reference the same live nonempty allocation.
    This invocation exits on the first test. No invalid dereference is needed. -/
theorem counterexample :
    Inputs (range obj .duplicate) (memory obj .duplicate) (data obj .duplicate) ∧
    Suffix (range obj .duplicate) (memory obj .duplicate) 1 (data obj .duplicate) (ptr obj 1) ∧
    (data obj .duplicate).count (range obj .duplicate).key = 2 ∧
    obj.slots (data obj .duplicate).length = 12 ∧
    (0 : Nat) ≠ (data obj .duplicate).count (range obj .duplicate).key ∧
    Changes (memory obj .duplicate) (Method.padded (memory obj .duplicate) 3) 3 (· = 2) ∧
    To Pair.invA entry exitState ∧ RollbackTrace.Walk Pair.invA .all entry [] exitState :=
  ⟨input _ _,prepared _ _,rfl,rfl,by decide,Changes.holes _ _ _,returned,LifetimeComposition.progress returned⟩

def operator : Option Func → Option String
  | some f => match (expression f [0,0,0]) with
    | .binary _ sym _ _ => some sym
    | _ => none
  | none => none

def plan : Plan := .both (.site objectCall.key 11 [1,0]) (.call cmp.key)
def world (p : Program) : World Unit := ⟨p,⟨[],[],0⟩,(),[]⟩
def prior : Plan.Receipt Unit plan :=
  ⟨(),[],plan.capture (world Pair.a),plan.resolve (world Pair.a)⟩

theorem stale :
    objectCall.key = obj.name ∧ cmp.key = obj.neq ∧
    cmp.signature = (cpp_select% (select Pair.a_declarations
      (.method "bounded::Position<int>" "operator!=") (some "bool (const Position<int> &) const"))).signature ∧
    Pair.invA.funcs[11]? = some objectCall.fn ∧
    (match expression objectCall.fn [1,0] with | .call _ key _ => some key | _ => none) = some cmp.key ∧
    operator (some cmp.fn) = some "==" ∧
    ¬ Plan.Matches (world Pair.invA) prior := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun h => ?_⟩
  have bad : some "==" = some "!=" :=
    congrArg (fun r : plan.Inputs => operator r.2.functions.head?) h.reads
  exact (by decide : some "==" ≠ some "!=") bad

INDEPENDENT
#print axioms returned
#print axioms counterexample
#print axioms stale
end Theseus.Tests.InvCount.Broken'''

MOVED = '''def location : Option Focus → String
  | some ⟨_,_,_,.expr e⟩ => e.info.atLoc
  | _ => ""

theorem guardTrace : ¬ Plan.Matches (world Pair.invA) prior := by
  intro ok
  have bad : location (shape.capture (world Pair.invA)).1 ≠ location prior.inputs.1 := by decide
  exact bad (congrArg (fun r : shape.Inputs => location r.1) ok.reads)'''

STABLE = '''theorem guardTrace : Plan.Matches (world Pair.invA) prior :=
  ⟨by simp [World.Settled,world],rfl,rfl,rfl⟩'''

LOCATION = '''  let location := fun f : Func => (expression f [1,1,0,1,0,0]).info.atLoc
  have bad : location objectCall.fn ≠ location original := by decide
  exact bad (congrArg location eq)'''

OPCODE = '''  let opcode := fun f : Func => match expression f [1,1,0,1,0,0] with
    | .unary _ op _ _ => op
    | .binary _ op _ _ => op
    | _ => ""
  have bad : opcode objectCall.fn ≠ opcode original := by decide
  exact bad (congrArg opcode eq)'''


def sources(item):
    if item["case"] != "edit-a" or item["translations"][0]["module"] != "InvA":
        raise ValueError("expected A standalone native input")
    edits = item["edits"]
    result = {"InvCount.lean": RAW+"\n"}
    if "same-signature-operator" in edits:
        result["InvChanged.lean"] = BROKEN.replace("INDEPENDENT", SAME if len(edits) == 1 else "")+"\n"
    else:
        body = "theorem changed : objectCall.fn = original := rfl"
        if {"move-site", "rename-binder", "reachable-definition"}.intersection(edits):
            proof = OPCODE if "reachable-definition" in edits else LOCATION
            body = """theorem changed : objectCall.fn.params = original.params ∧ objectCall.fn ≠ original := by
  refine ⟨rfl,fun eq => ?_⟩
""" + proof
        source = GOOD.replace("TRACE", MOVED if "move-site" in edits else STABLE)
        result["InvObject.lean"] = source.replace("BODY", body)+"\n"
    result["InvCountAudit.lean"] = audit(item)
    return result


def roster(item):
    edits = item["edits"]
    out = {"InvCount": "operation exactBody checked contract client witness".split()}
    if "same-signature-operator" in edits:
        out["InvChanged"] = ["Broken." + k for k in (
            (["hidden"] if len(edits) == 1 else []) + ["returned", "counterexample", "stale"])]
    else:
        out["InvObject"] = ["ObjectProof." + k for k in
                            "accepted contract client binding witness changed guardTrace".split()]
    out["InvCountAudit"] = []
    return {m: ["Theseus.Tests.InvCount." + n for n in ns] for m, ns in out.items()}


def output(item, module, text):
    roots = roster(item)[module]
    if text.splitlines() != [f"'{r}' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]:
        raise ValueError("wrong signed-count observations " + module)
    return roots


def audit(item):
    broken = "same-signature-operator" in item["edits"]
    module = "InvChanged" if broken else "InvObject"
    # Trace witnesses and clients separately. Each step reads actual term
    # values and types, including opaque proofs and generated declarations.
    out = f"""import {module}
import tests.framework.AuditModules
namespace Theseus.Tests.InvCount
open Lean Framework.Algorithm.Count
set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env [`InvA,`InvCount,`{module}] [] [``Pair.invA]
  checkPass env [``client] [``witness] [``Pair.invA,``contract,``checked,``Accepted.implementation,
    ``Ready.increment,``Logic.Indexed.eval_assign,``Logic.Eval.preinc]
  checkPass env [``witness] [``contract] [``Pair.invA,``checked,``observed,``Operations.invoke]
"""
    if broken:
        out += """  checkPass env [``Broken.counterexample] [``contract,``observed,``Broken.stale]
    [``Pair.invA,``Broken.returned,``Silent.sound,``Silent.diamond,``CountRuns.prepared]
  checkPass env [``Broken.stale] [``Broken.counterexample] [``Pair.invA,``Broken.prior]
"""
    else:
        out += """  checkPass env [``ObjectProof.client] [``contract,``ObjectProof.witness,``ObjectProof.guardTrace]
    [``Pair.invA,``ObjectProof.contract,``ObjectProof.accepted,``Accepted.implementation,
     ``Accepted.objectTest,``Accepted.objectMove,``Accepted.objectAccess,``Ready.increment]
  checkPass env [``ObjectProof.witness] [``ObjectProof.contract] [``Pair.invA,``ObjectProof.accepted,
    ``observed,``Operations.invoke]
"""
    return out + "end Theseus.Tests.InvCount\n"
