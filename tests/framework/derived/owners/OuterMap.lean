import AccumulatorLifetime
import TransportSource
import Theseus.Framework.ShiftInverse

/-! Transport storage obligations for arbitrary accumulator plans. A
    field permutation can only change the part of the view exposed by
    support. The location, ticket keys and writes stay fixed. -/
noncomputable section
namespace ProjectedScope.Outer
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport
open Accumulator Accumulator.Client Iris Iris.BI
local bi (IProp CppGF)

abbrev Predicate := Memory → Site → Prop

def view (ok : Predicate) : View Site := {concrete with supports := ok}

structure Preserves (d : Shift) (ok : Predicate) : Prop where
  forward : ∀ {m s}, Supports m s → ok (d.action.memory m) s
  back : ∀ {m s}, ok m s → Supports (d.action.memory m) s

variable {d : Shift} {ok : Predicate} {p : Program} {a : Names} {plan : Plan}
  {γ : GName} {m out : Memory} {s : Site} {k : Code} {vs : Stack} {n : Int} {spent : Nat}

theorem Preserves.frame (h : Preserves d ok) (live : ok m s)
    (change : Changes m out spent (fun _ => False)) : ok out s := by
  have before := h.back live
  have step := TransportSource.changes d.action change
  obtain ⟨cells,pres⟩ := before.member
  have lt := (Array.getElem?_eq_some_iff.mp before.direct.present).choose
  have lm := (Array.getElem?_eq_some_iff.mp pres).choose
  have next : Supports (d.action.memory out) s :=
    ⟨before.direct.transport (step.same _ lt id) (step.runtime before.direct.runtime),
      before.before,cells,(step.same _ lm id).trans pres⟩
  simpa only [Shift.involution] using h.forward next

theorem binding (d : Shift) (plan : Plan) :
    Local (d.action.memory (Single.installed plan.id plan.start)) plan.id (Single.site plan.id).loc := by
  have old := Single.localBinding (id := plan.id) (n := plan.start)
  obtain ⟨b,h,lt,arr⟩ := old.standalone
  exact ⟨old.lookup,old.nz,_,Action.present h,lt,arr⟩

theorem issue (d : Shift)
    (exec : Exec p (.seq [plan.declare a]) Single.before
      (d.action.memory (Single.installed plan.id plan.start)))
    (checked : (checkBatch (Single.installed plan.id plan.start)
      (resources (Single.site plan.id) plan.start)).isSome) :
    Rule γ p (.live (.exec (.seq [plan.declare a]) :: k) vs Single.before)
      Single.before iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧
        out = d.action.memory (Single.installed plan.id plan.start)⌝ ∗
        own γ (Single.site plan.id) plan.start)) := by
  have unique : ((resources (Single.site plan.id) plan.start).map Prod.fst).Nodup := by
    simp [resources,Single.site,Site.field,ownerKey,cellKey]
  have fresh := issue_checked (γ := γ) unique checked
  have enter : heap γ Single.before ⊢ heap γ {} :=
    heap.transport (fun _ _ h => h) rfl
  refine Rule.lift (exit := .fall) (out := d.action.memory (Single.installed plan.id plan.start))
    (exec k vs) ?_
  rw [Action.heap_eq]
  iintro ⟨W,-⟩
  ihave W := enter $$ W
  imod fresh $$ W with ⟨W,H⟩
  imodintro
  unfold own
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem identity (owner name : String) (m : Memory) :
    (⟨owner,name,name⟩ : Shift).action.memory m = m := by
  let d : Shift := ⟨owner,name,name⟩
  have eq (b : Block) : d.action.block b = b := by
    have val (x : String) : d.field x = x := by
      by_cases h : x = name <;> simp [d,Shift.field,h]
    have same : (b.fields.map fun f => {f with id := d.field f.id}) = b.fields := by
      simp [val]
    simp [Action.block,Shift.action,same]
  have same (x : Option Block) : x.map d.action.block = x := by cases x <;> simp [eq]
  change d.action.memory m = m
  simp [Action.memory,show Option.map d.action.block = id from funext same]

end ProjectedScope.Outer
