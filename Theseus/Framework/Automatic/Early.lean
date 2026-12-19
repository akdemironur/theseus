import Theseus.Framework.Automatic.Finish

/-! A return from a nested empty block can still have an arbitrary
statement suffix in its enclosing scope. Both the empty scope and the
active lexical inventory must be retired. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {m : Memory} {rest : List Scope}
  {xs : List α} {n d : Nat} {γ : GName} {k : Code} {vs : Stack}
  {x z : Int} {e : Expr} {ss : List Stmt}

def Local (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (e : Expr) (x : Int) :=
  ∀ {m rest γ}, Frame L xs rest n m →
    iprop(heap γ m ∗ L.resources γ xs ⊢ ⌜Eval p e m.enter (.num x) m.enter⌝)

theorem earlyJump (ss : List Stmt) :
    To p (.live (.jump .ret :: (ss.map Instr.exec ++ End.normal.suffix)) vs m)
      (.live (.leave :: .jump .ret :: endCall) vs m) := by
  have plan : Theseus.unwind .ret (ss.map Instr.exec ++ End.normal.suffix) =
      .leave :: .jump .ret :: endCall := by
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine Segment.one ?_ rfl
  change [State.live (Theseus.unwind .ret _) vs m] = _
  rw [plan]

theorem Run.inner (read : Local L p xs n e z) (answer : z = x)
    (cleanup : Cleanup L p xs d) (space : n + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some e)] :: ss) x := by
  subst z
  intro γ Q m finish frame
  have leave := cleanup (γ := γ) (k := .jump .ret :: endCall) (vs := [.num x])
    frame.live frame.scopes rfl (by rwa [frame.size])
  iintro ⟨W,A⟩
  ihave %load := read frame $$ [$W $A]
  have path : To p (.live ((.block [.ret (some e)] :: ss).map Instr.exec ++ End.normal.suffix) [] m)
      (.live (.leave :: .jump .ret :: endCall) [.num x] m) :=
    Arguments.block.trans ((Arguments.ret load).trans ((Arguments.jumpScope rfl).trans (earlyJump ss)))
  iapply path.wp (leave.use (fun e out v => by
    iintro ⟨W,%facts⟩
    obtain ⟨rfl,done⟩ := facts
    simp only [resume,List.nil_append]
    iapply finish _ _ done.scopes (done.empty frame) $$ W)) $$ [$W $A]

end Theseus.Framework.Automatic
