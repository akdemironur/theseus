import AlternativeModel
import AccumulatorClient
import Theseus.Framework.Construct
import Theseus.Logic.Transfer

/-! The replacement constructor creates separate base and accepted cells.
    Cleanup retires them in reverse declaration order. In particular the
    caller no longer has access to either field when the root expires. -/
noncomputable section
namespace Accumulator.Client.Double
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework Iris Iris.BI
open Accumulator.Alt
local bi (IProp CppGF)

def before := ({} : Memory).enter
def site (id : String) : Site :=
  ⟨id,before.blocks.size,before.blocks.size + 1,before.blocks.size + 2⟩

def scopes (id : String) : List Scope :=
  let s := site id
  [Memory.schedule {names := [(id,s.loc)],owned := [s.root]} s.loc "",{}]

def scalar (n : Int) := (∅ : Std.TreeMap Nat Value).insert 0 (.num n)

def activation (id : String) (base : Int) (accepts : Std.TreeMap Nat Value) (spent : Nat) : Memory :=
  let s := site id
  ⟨(none :: some s.header :: some (s.member 0 (scalar base)) :: some (s.member 1 accepts) ::
    none :: none :: List.replicate spent none).toArray,scopes id⟩

def installed (id : String) (n : Int) := activation id n (scalar 0) 0

variable {p : Program} {m : Memory} {id : String} {start n b x : Int} {spent : Nat}
  {cells : Std.TreeMap Nat Value} {γ : GName} {k : Code} {vs : Stack}

theorem live : Supports (installed id n) (site id) :=
  ⟨⟨Nat.one_ne_zero,rfl,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,Nat.lt_succ_self 1,
    Nat.lt_succ_self 2,⟨scalar n,rfl⟩,⟨scalar 0,rfl⟩⟩

theorem localBinding : Local (installed id n) id (site id).loc := by
  refine ⟨?_,Nat.one_ne_zero,(site id).header,rfl,Nat.zero_lt_one,rfl⟩
  simp [Memory.lookup,installed,activation,scopes,Memory.schedule,List.lookup]
  rfl

def removed (id : String) (spent : Nat) : Memory :=
  ⟨(none :: none :: none :: none :: none :: none :: List.replicate spent none).toArray,scopes id⟩

private def ending (id : String) (start : Int) (cells : Std.TreeMap Nat Value) (spent : Nat)
    (base accepted : Phase) : Memory :=
  let s := site id
  ⟨(none :: some {s.header with phase := .destroying} ::
      some {s.member 0 (scalar start) with phase := base} ::
      some {s.member 1 cells with phase := accepted} ::
      none :: none :: List.replicate spent none).toArray,scopes id⟩

private theorem retireAccepted :
    Dispose p "" (.loc (site id).accepted) (ending id start cells spent .live .live)
      (ending id start cells spent .live .ended) [] :=
  Dispose.leaf rfl rfl rfl

private theorem retireBase :
    Dispose p "" (.loc (site id).base) (ending id start cells spent .live .ended)
      (ending id start cells spent .ended .ended) [] :=
  Dispose.leaf rfl rfl rfl

private theorem release :
    (ending id start cells spent .ended .ended).finishDestruction (.loc (site id).loc) =
      removed id spent := rfl

theorem dispose : Dispose p "" (.loc (site id).loc)
    (activation id start cells spent) (removed id spent) [] := by
  let s := site id
  let cur := ending id start cells spent .live .live
  have path : Dispose p "" (.loc s.loc) (activation id start cells spent)
      ((ending id start cells spent .ended .ended).finishDestruction (.loc s.loc)) [] :=
    Dispose.implicit (mid := cur) (xs := [("",.loc s.accepted),("",.loc s.base)]) rfl rfl
      (.cons retireAccepted (.cons retireBase .nil)) rfl
  rwa [release] at path

theorem retire :
    To p (.live (.leave :: k) vs (activation id start cells spent))
      (.live k vs {removed id spent with scopes := [{}]}) := by
  have cleanup : Drain p [("",.loc (site id).loc)] (activation id start cells spent)
      (removed id spent) [] := .cons dispose .nil
  exact cleanup.leave rfl

/-- Only the accepted counter may have changed. In particular the base
    member remains exactly as initialized, even its private cells. -/
theorem normalize (support : Supports m (site id))
    (change : Changes (installed id start) m spent (fun j => j = (site id).second)) :
    ∃ cells, m = activation id start cells spent := by
  obtain ⟨cs,hc⟩ := support.second
  have size : m.blocks.size = 6 + spent := change.size
  have blocks : m.blocks = (activation id start cs spent).blocks := by
    apply Array.ext_getElem?
    intro j
    match j with
    | 0 => exact change.dead _ rfl
    | 1 => exact support.direct.present
    | 2 => exact change.same 2 (by change 2 < 6; decide) (by change 2 ≠ 3; decide)
    | 3 => exact hc
    | 4 => exact change.dead _ rfl
    | 5 => exact change.dead _ rfl
    | i+6 =>
      simp only [activation,List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_replicate]
      split
      · exact change.retired _ (by change 6 ≤ i+6; omega) (by omega)
      · exact Array.getElem?_eq_none (by omega)
  have scope : m.scopes = (activation id start cs spent).scopes := change.scopes
  refine ⟨cs,?_⟩
  cases m
  simp only at blocks scope
  rw [blocks,scope]

theorem covered (valid : Valid (activation id start cells spent) key entry) :
    key ∈ (resources (site id) b x).map Prod.fst := by
  obtain ⟨block,hb⟩ := valid.present
  have atSite : key.1 = (site id).root ∨ key.1 = (site id).first ∨ key.1 = (site id).second := by
    generalize key.1 = j at *
    match j with
    | 0 => cases hb
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr (Or.inl rfl)
    | 3 => exact Or.inr (Or.inr rfl)
    | 4 => cases hb
    | 5 => cases hb
    | i+6 =>
      simp only [activation,List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_replicate] at hb
      split at hb <;> cases hb
  simp only [resources,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,_root_.or_false]
  rcases atSite with h|h|h
  · exact .inl (valid.record (b := (site id).header) (name := cls) h rfl rfl)
  · exact .inr ((valid.single (b := (site id).member 0 (scalar start)) h rfl rfl).imp (fun x => x) Or.inl)
  · exact .inr (.inr (.inr (valid.single (b := (site id).member 1 cells) h rfl rfl)))

theorem empty : Reclaimed (removed id spent) := by
  intro j b
  simp only [removed,List.getElem?_toArray]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => intro h; cases h
  | i+6 =>
    simp only [List.getElem?_cons_succ,List.getElem?_replicate]
    split <;> intro h <;> cases h

theorem issue {a : Names} {plan : Plan}
    (exec : Exec p (.seq [plan.declare a]) before (installed plan.id plan.start))
    (checked : (checkBatch (installed plan.id plan.start)
      (resources (site plan.id) plan.start 0)).isSome) (bound : Bound plan.start) :
    Rule γ p (.live (.exec (.seq [plan.declare a]) :: k) vs before) before iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out = installed plan.id plan.start⌝ ∗
        own γ (site plan.id) plan.start)) := by
  have unique : ((resources (site plan.id) plan.start 0).map Prod.fst).Nodup := by
    change ([ownerKey 1,ownerKey 2,cellKey ⟨2,0⟩,ownerKey 3,cellKey ⟨3,0⟩] : List Key).Nodup
    decide
  have fresh := issue_checked (γ := γ) unique checked
  have enter : heap γ before ⊢ heap γ {} :=
    heap.transport (fun _ _ h => h) rfl
  refine Rule.lift (exit := .fall) (out := installed plan.id plan.start) (exec k vs) ?_
  iintro ⟨W,-⟩
  ihave W := enter $$ W
  imod fresh $$ W with ⟨W,H⟩
  imodintro
  iframe W
  isplitr [H]
  · ipureintro
    exact ⟨rfl,rfl,rfl⟩
  unfold own
  iexists plan.start, (0 : Int)
  iframe H
  ipureintro
  exact ⟨bound.1,Int.le_refl _,Int.add_zero _⟩

theorem leave (support : Supports m (site id))
    (change : Changes (installed id start) m spent (fun j => j = (site id).second)) :
    Rule γ p (.live (.leave :: k) vs m) m (own γ (site id) n) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out.scopes = [{}] ∧
        out.blocks.size = m.blocks.size ∧ Reclaimed out⌝)) := by
  obtain ⟨cs,rfl⟩ := normalize support change
  let out := {removed id spent with scopes := [{}]}
  have release : heap γ (activation id start cs spent) ∗ own γ (site id) n ⊢ |==> heap γ out := by
    unfold own
    iintro ⟨W,%b,%x,-,H⟩
    have collect : heap γ (activation id start cs spent) ∗ tickets γ (resources (site id) b x) ⊢
        |==> heap γ out := Batch.retire (fun _ _ v outside => (outside (covered v)).elim)
    iapply collect $$ [$W $H]
  refine Rule.lift (exit := .fall) (out := out) retire ?_
  iintro H
  imod release $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,rfl,rfl,empty (id := id)⟩

def lifetime {a : Names} {plan : Plan}
    (exec : Exec p (.seq [plan.declare a]) before (installed plan.id plan.start))
    (checked : (checkBatch (installed plan.id plan.start)
      (resources (site plan.id) plan.start 0)).isSome) :
    Lifetime p a view plan 5 where
  site := site plan.id
  installed := installed plan.id plan.start
  live := live
  binding := localBinding
  slots := rfl
  declare := fun _ _ _ _ bound => issue exec checked bound
  leave := fun _ _ _ _ _ _ _ _ support change => leave support change

#print axioms dispose
#print axioms normalize
#print axioms retire
#print axioms covered
#print axioms issue
#print axioms leave
#print axioms lifetime
end Accumulator.Client.Double
