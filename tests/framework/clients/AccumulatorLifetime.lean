import Accumulator
import AccumulatorClient
import Theseus.Framework.Construct
import Theseus.Logic.Transfer

/-! The fresh caller starts in the empty machine. The declaration owns
    the root and its member. Both by-value constructor parameters expire
    before publication. A method may change the member and reserve more
    transient slots. The caller must reclaim even this changed object. -/
noncomputable section
namespace Accumulator.Client.Single
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework Iris Iris.BI
local bi (IProp CppGF)

def before := ({} : Memory).enter
def site (id : String) : Site :=
  ⟨id,before.blocks.size,before.blocks.size + 1⟩

def scopes (id : String) : List Scope :=
  let s := site id
  [Memory.schedule {names := [(id,s.loc)],owned := [s.root]} s.loc "",{}]

def activation (id : String) (cells : Std.TreeMap Nat Value) (spent : Nat) : Memory :=
  let s := site id
  ⟨(none :: some s.header :: some (s.image cells) :: none :: none ::
    List.replicate spent none).toArray,scopes id⟩

def installed (id : String) (n : Int) :=
  activation id ((∅ : Std.TreeMap Nat Value).insert 0 (.num n)) 0

variable {p : Program} {m : Memory} {id : String} {start n : Int} {spent : Nat}
  {cells : Std.TreeMap Nat Value} {γ : GName} {k : Code} {vs : Stack}

theorem live : Supports (installed id n) (site id) :=
  ⟨⟨Nat.one_ne_zero,rfl,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,Nat.lt_succ_self 1,
    ⟨(∅ : Std.TreeMap Nat Value).insert 0 (.num n),rfl⟩⟩

theorem localBinding : Local (installed id n) id (site id).loc := by
  refine ⟨?_,Nat.one_ne_zero,(site id).header,rfl,Nat.zero_lt_one,rfl⟩
  simp [Memory.lookup,installed,activation,scopes,Memory.schedule,List.lookup]
  rfl

def removed (id : String) (spent : Nat) : Memory :=
  ⟨(none :: none :: none :: none :: none :: List.replicate spent none).toArray,scopes id⟩

theorem dispose :
    Dispose p "" (.loc (site id).loc) (activation id cells spent) (removed id spent) [] := by
  let s := site id
  let m := activation id cells spent
  let cur := {m with blocks := m.blocks.setIfInBounds s.root
                                (some {s.header with phase := .destroying})}
  have scalar : Dispose p "" (.loc s.field) cur (cur.finishDestruction (.loc s.field)) [] :=
    Dispose.leaf rfl rfl rfl
  exact Dispose.implicit (mid := cur) (xs := [("",.loc s.field)]) rfl rfl
    (.cons scalar .nil) rfl

theorem retire :
    To p (.live (.leave :: k) vs (activation id cells spent))
      (.live k vs {removed id spent with scopes := [{}]}) := by
  have cleanup : Drain p [("",.loc (site id).loc)] (activation id cells spent) (removed id spent) [] :=
    .cons dispose .nil
  exact cleanup.leave rfl

theorem normalize (support : Supports m (site id))
    (change : Changes (installed id start) m spent (fun j => j = (site id).member)) :
    ∃ cells, m = activation id cells spent := by
  obtain ⟨cs,hc⟩ := support.member
  have size : m.blocks.size = 5 + spent := change.size
  have blocks : m.blocks = (activation id cs spent).blocks := by
    apply Array.ext_getElem?
    intro j
    match j with
    | 0 => exact change.dead _ rfl
    | 1 => exact support.direct.present
    | 2 => exact hc
    | 3 => exact change.dead _ rfl
    | 4 => exact change.dead _ rfl
    | i+5 =>
      simp only [activation,List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_replicate]
      split
      · exact change.retired _ (by change 5 ≤ i+5; omega) (by omega)
      · exact Array.getElem?_eq_none (by omega)
  have scope : m.scopes = (activation id cs spent).scopes := change.scopes
  refine ⟨cs,?_⟩
  cases m
  simp only at blocks scope
  rw [blocks,scope]

theorem covered (valid : Valid (activation id cells spent) key entry) :
    key ∈ (resources (site id) n).map Prod.fst := by
  obtain ⟨b,hb⟩ := valid.present
  have atSite : key.1 = (site id).root ∨ key.1 = (site id).member := by
    generalize key.1 = j at *
    match j with
    | 0 => cases hb
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | 3 => cases hb
    | 4 => cases hb
    | i+5 =>
      simp only [activation,List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_replicate] at hb
      split at hb <;> cases hb
  simp only [resources,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,_root_.or_false]
  rcases atSite with h|h
  · exact .inl (valid.record (b := (site id).header) (name := cls) h rfl rfl)
  · exact .inr (valid.single (b := (site id).image cells) h rfl rfl)

theorem empty : Reclaimed (removed id spent) := by
  intro j b
  simp only [removed,List.getElem?_toArray]
  match j with
  | 0 | 1 | 2 | 3 | 4 => intro h; cases h
  | i+5 =>
    simp only [List.getElem?_cons_succ,List.getElem?_replicate]
    split <;> intro h <;> cases h

theorem issue {a : Names} {plan : Plan}
    (exec : Exec p (.seq [plan.declare a]) before (installed plan.id plan.start))
    (checked : (checkBatch (installed plan.id plan.start)
      (resources (site plan.id) plan.start)).isSome) :
    Rule γ p (.live (.exec (.seq [plan.declare a]) :: k) vs before) before iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out = installed plan.id plan.start⌝ ∗
        own γ (site plan.id) plan.start)) := by
  have unique : ((resources (site plan.id) plan.start).map Prod.fst).Nodup := by
    change ([ownerKey 1,ownerKey 2,cellKey ⟨2,0⟩] : List Key).Nodup
    decide
  have fresh := issue_checked (γ := γ) unique checked
  have enter : heap γ before ⊢ heap γ {} :=
    heap.transport (fun _ _ h => h) rfl
  refine Rule.lift (exit := .fall) (out := installed plan.id plan.start) (exec k vs) ?_
  iintro ⟨W,-⟩
  ihave W := enter $$ W
  imod fresh $$ W with ⟨W,H⟩
  imodintro
  unfold own
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem leave (support : Supports m (site id))
    (change : Changes (installed id start) m spent (fun j => j = (site id).member)) :
    Rule γ p (.live (.leave :: k) vs m) m (own γ (site id) n) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out.scopes = [{}] ∧
        out.blocks.size = m.blocks.size ∧ Reclaimed out⌝)) := by
  obtain ⟨cs,rfl⟩ := normalize support change
  let out := {removed id spent with scopes := [{}]}
  have release : heap γ (activation id cs spent) ∗ own γ (site id) n ⊢ |==> heap γ out :=
    Batch.retire (fun _ _ v outside => (outside (covered v)).elim)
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
      (resources (site plan.id) plan.start)).isSome) :
    Lifetime p a concrete plan 4 where
  site := site plan.id
  installed := installed plan.id plan.start
  live := live
  binding := localBinding
  slots := rfl
  declare := fun _ _ _ _ _ => issue exec checked
  leave := fun _ _ _ _ _ _ _ _ support change => leave support change

#print axioms dispose
#print axioms normalize
#print axioms retire
#print axioms covered
#print axioms issue
#print axioms leave
#print axioms lifetime
end Accumulator.Client.Single
