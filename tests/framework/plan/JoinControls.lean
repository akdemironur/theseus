import JoinGate
import JoinIteratorControls

namespace GateJoin
open Theseus Framework Framework.Automatic Logic Logic.Indexed

theorem missingOrder {p : Program} {i : Info} {e r : Expr}
    (orders : incoming p i "!=" e r = both i "!=" e r)
    (m : Memory) (k : Code) (vs : Stack) (only : State) :
    CoreLife.outgoing p (.live (.eval (.binary i "!=" e r) :: k) vs m) ≠ [only] := by
  have all := congrFun (congrFun (congrFun orders m) k) vs
  unfold incoming both at all
  rw [all]
  intro eq
  cases congrArg List.length eq

theorem noChargedSkip {α : Type} {L : Ledger α} {p : Program} {ys zs : List α}
    {n : Nat} {stop : Bool} {f : Expr} {v : Value} {d : Nat}
    (skipped : Right L p ys n stop f stop v zs d) : d = 0 ∧ zs = ys := by
  cases stop <;> cases skipped <;> exact ⟨rfl,rfl⟩

end GateJoin

namespace IteratorJoin
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
    {mid : Memory} {γ : GName} {tag : Bool} {r : Result} {w : Word}

theorem noStaleWord (cut : Join.At (site c γ a k vs) a.m tag r (.value .unit) mid w)
    {wrong : Word} (changed : w ≠ wrong) :
    ¬Join.At (site c γ a k vs) a.m tag r (.value .unit) mid wrong :=
  fun stale => changed (cut.word.trans stale.word.symm)

theorem noRaisedArm (ex : ExceptionObject) :
    ¬Join.At (site c γ a k vs) a.m tag r (.raised ex) mid w := by
  intro cut
  cases cut.exit

theorem handlerMismatch :
    site c γ a (.barrier :: k) vs ≠ site c γ a k vs := by
  intro eq
  have len := congrArg (fun j => j.code.length) eq
  simp [site,common] at len

/-- Exercise the actual proof type at different continuation indices
    and with different external resources, before framing correctly. -/
theorem framed (spec : Caller.Spec p c) (h : Assumptions c a k) (F : Assertion) :
    Rule γ p (input a k vs) a.m iprop(own c γ a ∗ F) k vs
      (fun e m w => iprop(result c γ a e m w ∗ F)) := by
  have proof := joined (γ:=γ) (vs:=vs) spec h
  fail_if_success exact proof
  fail_if_success
    have lost : Rule γ p (input a k vs) a.m (own c γ a) k vs
        (fun e m w => iprop(result c γ a e m w ∗ F)) := proof
  fail_if_success
    have wrong : Rule γ p (input a (.barrier :: k) vs) a.m (own c γ a)
        (.barrier :: k) vs (result c γ a) := proof
  fail_if_success
    have stale : Rule γ p (input a k (.unit :: vs)) a.m (own c γ a)
        k (.unit :: vs) (result c γ a) := proof
  exact proof.frame F

#print axioms framed
end IteratorJoin
