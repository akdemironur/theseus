import WideFrame
import Theseus.Logic.CheckedBatch

/-! Open instruction-level caller. Carry the receiver below reset arguments
    for the readback call. Preserve the arbitrary outer stack and frame. -/
noncomputable section
namespace OwnerReset.Wide.Client
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Iris Iris.BI
local bi (IProp CppGF)

def Observer (p : Program) (key : String) :=
  ∀ {m s q}, Ready m s q → Method.Observation p m s.loc key .none (Unique.ptr q)

def RoundTrip (a : Args) (p : Program) (key : String) (y : Unique.Holding)
    (cost : Nat) (events : Word) : Prop :=
  ∀ (γ : GName) (i g : Info) (order : List Nat) (stack vs : Stack) (k : Code),
    gather order stack = ([.ptr a.s.loc,Unique.ptr (Unique.targetOf y)],.ptr a.s.loc :: vs) →
    Object.Ordinary k → a.m.blocks.size + cost + 1 ≤ 2^31 →
    Rule γ p (.live (.invoke i reset.key order :: .drop :: .invoke g key [0] :: k) stack a.m)
      a.m iprop(tickets γ (resources a.s a.x) ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value (Unique.ptr (Unique.targetOf y)) ∧ ev = events ∧
        out.blocks.size = a.m.blocks.size + cost + 1 ∧
        out.blocks[a.s.root+1]? = a.m.blocks[a.s.root+1]? ∧
        ∃ mid, Ready mid a.s (Unique.targetOf y) ∧
          Unique.Post a.m mid cost (· = a.s.member) (Unique.targetOf a.x) ∧
          out = Method.padded mid 1⌝ ∗ tickets γ (resources a.s y)))

theorem use {a : Args} {p : Program} {y : Unique.Holding} {key : String}
    {cost : Nat} {events : Word} (resetRule : Transfer a p y cost events)
    (getter : Observer p key) : RoundTrip a p key y cost events := by
  intro γ i g order stack vs k gathered ok room hist post frame next
  have rest : Object.Ordinary (.drop :: .invoke g key [0] :: k) := fun m v => ok m v
  refine resetRule γ i order stack _ _ gathered rest (by omega) hist post frame ?_
  intro e mid ev
  iintro ⟨W,⟨%facts,T⟩,F⟩
  obtain ⟨rfl,rfl,h,mark,effect⟩ := facts
  have size := effect.size
  have path : To p (.live (.drop :: .invoke g key [0] :: k) (.unit :: .ptr a.s.loc :: vs) mid)
      (.live k (Unique.ptr (Unique.targetOf y) :: vs) (Method.padded mid 1)) :=
    To.step rfl rfl (getter h g [0] _ _ _ rfl ok (by change mid.blocks.size + 1 ≤ _; omega))
  have keep : heap γ mid ⊢ heap γ (Method.padded mid 1) :=
    heap.transport (fun _ _ hb => (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb)
      h.field.runtime
  have done := next (.value (Unique.ptr (Unique.targetOf y))) (Method.padded mid 1) ev
  simp only [resume] at done ⊢
  iapply path.wp done
  ihave W := keep $$ W
  iframe W T F
  ipureintro
  exact ⟨trivial,trivial,by simp [Method.padded,Object.holes_size,size],
    (Object.holes_at (Array.getElem?_eq_some_iff.mp h.tag.present).choose 1).trans mark,
    mid,h,effect,rfl⟩

def site : Site := ⟨"receiver",2,31⟩
def old : Unique.Holding := some (1,23)
def fresh : Unique.Holding := some (5,17)
def allocation (n : Int) : Block :=
  {storage := .dynamic false, ty := some .int, size := 1, fill := .uninit
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num n)}
def store : Memory :=
  {blocks := #[none,some (allocation 23),some (site.header .live),some site.flag,
    some (site.image (some 1)),some (allocation 17)]}
def actual : Args := ⟨store,site,old⟩
def batch := resources site old ++ Unique.payload fresh

theorem supported : inputs actual := by
  have h : Ready store site (some 1) :=
    ⟨by decide,rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
      ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
      allocation 23,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact h.supports

theorem issued (γ : GName) :
    heap γ {} ⊢ |==> (heap γ store ∗ tickets γ (resources site old) ∗ Unique.asset γ fresh) := by
  have issue : heap γ {} ⊢ |==> (heap γ store ∗ tickets γ batch) :=
    issue_checked (by decide) rfl
  unfold batch at issue
  iintro W
  imod issue $$ W with ⟨W,T⟩
  ihave ⟨R,P⟩ := (tickets.append _ _).1 $$ T
  imodintro
  iframe W R
  iapply Unique.payload.asset.1 $$ P

def Both (p : Program) (key : String) (cost : Nat) : Prop :=
  RoundTrip actual p key none 8 (Replay.word store) ∧ RoundTrip actual p key fresh cost [] ∧
    ¬Unique.Apart old old ∧ (∀ γ, heap γ {} ⊢ |==>
      (heap γ store ∗ tickets γ (resources site old) ∗ Unique.asset γ fresh))

theorem both {p : Program} {key : String} {pay : Nat}
    (ops : ∀ a, inputs a → Parent a p pay) (getter : Observer p key) : Both p key pay := by
  have target : Unique.Target store (some 5) :=
    ⟨allocation 17,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨null,replace⟩ := ops actual supported
  exact ⟨use null getter,use (replace 5 17 target rfl) getter,fun h => h 1 rfl rfl,issued⟩

#print axioms use
#print axioms issued
#print axioms both
end OwnerReset.Wide.Client
end
