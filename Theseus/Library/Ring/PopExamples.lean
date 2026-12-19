import Theseus.Library.Ring.Reached
import Theseus.Library.Ring.PopRule
import Theseus.Library.Ring.Links

/-! At each reached pop_front site the same backing array still holds
all three physical values. Its logical sequence shrinks on each pop.
The client continuation after each invocation remains a premise. -/
namespace Theseus.Library.Ring.Reached
open Logic Logic.Indexed Circular

structure Removal (q : Buffer Int) (st : State) where
  site : Site
  m : Memory
  i : Info
  k : Code
  invoked : st = .live (.invoke i popFrontName [0] :: k) [.ptr site.loc] m
  live : Live site q.capacity m
  phase : Object.Ordinary k
  space : m.blocks.size + 12 ≤ 2^31
  unique : ((stateBatch site q).map Prod.fst).Nodup
  held : (checkBatch m (stateBatch site q)).isSome

def removal? (q : Buffer Int) (st : State) : Option (Removal q st) := do
  match hs : st with
  | .live (.invoke i fn [0] :: k) [.ptr a] m =>
    let s ← inspect m a q.capacity
    if h : fn = popFrontName ∧ k.all plain ∧ m.blocks.size + 12 ≤ 2^31 then
      let xs := stateBatch s.val q
      if cert : (xs.map Prod.fst).Nodup ∧ (checkBatch m xs).isSome then
        return ⟨s.val,m,i,k,by rw [hs,h.1,s.property.2],s.property.1,
          ordinary h.2.1,h.2.2,cert.1,cert.2⟩
      else none
    else none
  | _ => none

open Iris Iris.BI
noncomputable section
local bi (IProp CppGF)

variable {q : Buffer Int} {x : Int} {st : State} {γ : GName} {xs : List Int}
  {p : Program} {s : Site} {m : Memory}

theorem issue_state (rep : Represents q q.capacity xs)
    (unique : ((stateBatch s q).map Prod.fst).Nodup)
    (held : (checkBatch m (stateBatch s q)).isSome) :
    heap γ {} ⊢ |==> (heap γ m ∗ representation s q.capacity γ xs ∗
      owner γ s.base.block .auto .int q.capacity) := by
  have grant := issue_checked (γ := γ) unique held
  simp only [stateBatch,List.cons_append,List.nil_append,tickets,element_tickets] at grant
  unfold representation owner
  iintro H
  imod grant $$ H with ⟨W,D,F,U,L,O,A,B,C,E,T,K,S⟩
  imodintro
  iframe W K
  iexists q
  unfold ownBuffer fields storage Indices.own Counts.own owner cell
  iframe
  ipureintro
  exact rep

theorem Removal.pop (call : Removal q st) (link : Header.Linked library p)
    (x : Int) (xs : List Int) :
    Rule γ p st call.m (representation call.site q.capacity γ (x :: xs))
      call.k [] (concrete.afterPop call.site q.capacity γ x xs call.m) := by
  conv => arg 3; rw [call.invoked]
  exact pop_spec link _ _ x xs γ _ call.k [] call.live call.phase call.space _
    [0] [.ptr call.site.loc] rfl

def Removed (p : Program) (n : Nat) (x : Int) (xs : List Int) : Prop :=
  ∃ st, Reaches p .all (initial p) st ∧ ∃ (s : Site) (m : Memory) (i : Info) (k : Code),
    st = .live (.invoke i popFrontName [0] :: k) [.ptr s.loc] m ∧ Live s n m ∧
    ∀ γ w post, (∀ out, Live s n out → Changes m out 12 (popWrites s) →
      heap γ out ∗ representation s n γ xs ∗ owner γ s.base.block .auto .int n ⊢
        wp p (.live k [.num x] out) (w ++ Pop.events m) post) →
      heap γ {} ⊢ wp p st w post

theorem removed {depth : Nat} (link : Header.Linked library p)
    (rep : Represents q q.capacity (x :: xs))
    (found : (removal? q (advanceState p depth (initial p))).isSome) :
    Removed p q.capacity x xs := by
  let call := (removal? q (advanceState p depth (initial p))).get found
  refine ⟨_,path p depth _,call.site,call.m,call.i,call.k,call.invoked,call.live,?_⟩
  intro γ w post next
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod issue_state rep call.unique call.held $$ H with ⟨H,A,K⟩
  imodintro
  iapply call.pop (γ := γ) link x xs w post (owner γ call.site.base.block .auto .int q.capacity)
    (fun e out ev => by
      dsimp only [View.afterPop,concrete]
      iintro ⟨H,⟨%facts,A⟩,K⟩
      obtain ⟨rfl,rfl,live,change⟩ := facts
      simp only [resume]
      iapply next out live change $$ [$H $A $K])
  iframe

private def wrapped : Buffer Int := ⟨[40,20,30],3,1,3⟩

private theorem wrapped_rep : Represents wrapped 3 [20,30,40] :=
  Model.push_refines (Represents.pack ([10,20,30] : List Int) [] (by decide)) 40

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem window_pop_first : Removed window 3 20 [30,40] := by
  refine removed (q := wrapped) (depth := 1892) linkWindow wrapped_rep ?_
  decide +kernel

theorem window_pop_second : Removed window 3 30 [40] := by
  refine removed (q := wrapped.advance) (depth := 2167) linkWindow wrapped_rep.advance ?_
  decide +kernel

theorem window_pop_last : Removed window 3 40 [] := by
  refine removed (q := wrapped.advance.advance) (depth := 2442) linkWindow
    wrapped_rep.advance.advance ?_
  decide +kernel

end
end Theseus.Library.Ring.Reached
