import Program
import Theseus.Applications.OwnerRegistration
import Theseus.Framework.Spatial

/-! Each get on the two live bindings generates a separate Demand.
    Only the handle is passed to the method. The asset stays in the
    frame with the other bindings, including on the evaluated right. -/
noncomputable section
namespace MixOwner
open Theseus Library Library.Unique Applications.Owning Framework Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Unique.View} {s : Site} {h : Holding} {xs zs : List Item}
  {u i l k : Info} {v : Value} {id : String} {n : Nat}

def Demand (V : Unique.View) (s : Site) (h : Holding) (zs : List Item) :=
  ∀ γ, Take iprop((V.hold γ s (targetOf h) ∗ asset γ h) ∗ V.items γ zs)
    (V.hold γ s (targetOf h)) iprop(V.items γ zs ∗ asset γ h)

theorem direct : Demand V s h zs := by
  intro γ
  exact (Take.left (Take.first (Take.self _) _) _).use (sep_mono_right sep_comm.mp)

theorem call (method : Get p V)
    (cut : Focus id ⟨s,h⟩ ⟨s,h⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n+1 ≤ 2^31) (value : ptr (targetOf h) = v) (route : Demand V s h zs) :
    Automatic.Expression (interface V) p xs n
      (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))]) v xs 1 := by
  subst v
  intro m rest γ code stack ok ordinary
  have validAt : V.valid m s h := valid ok cut.before
  have self := observe (p := p) (k := k) (lookup ok found) validAt.1 ty cast
  have read := method γ m s (targetOf h) code stack ordinary validAt.1 validAt.2 (by rwa [ok.size])
  have before := arrange (γ := γ) V cut.before
  have after := arrange (γ := γ) V cut.after.symm
  rw [View.items,Unique.View.own] at before after
  refine Take.rule (read.nullary (i := u) self) (Take.before before (route γ)) ?_
  intro exit out word
  dsimp only [Unique.observed,result,interface]
  iintro ⟨⟨%facts,H⟩,F,A⟩
  obtain ⟨rfl,rfl,_,_,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,stable ok post⟩
  iapply after
  iframe

open Lean Elab Tactic in
elab "owner_cost " label:str " => " action:tacticSeq : tactic => do
  let start ← IO.monoNanosNow
  let beats ← IO.getNumHeartbeats
  evalTactic action
  let ticks := (← IO.getNumHeartbeats) - beats
  let ns := (← IO.monoNanosNow) - start
  logInfo m!"owner-cost {label.getString} ns={ns} beats={ticks} goals={(← getGoals).length}"

#print axioms direct
#print axioms call
end MixOwner
