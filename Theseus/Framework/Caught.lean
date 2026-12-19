import Theseus.Logic.IndexedRules
import Theseus.Logic.ReturnRules

/-! Evaluate one discarded expression inside a protected lexical scope.
The supplied rule must cover every outcome with the handler installed.
The continuation still owes scope exit and, where applicable, handling. -/
namespace Theseus.Framework
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem attempted {p : Program} {m : Memory} {γ : GName} {k : Code} {vs : Stack}
    {e : Expr} {P F : Assertion} {Q : Ensures} {w : Word} {Φ : Post}
    (handlers : List (Option Param × Stmt))
    (runtime : m.constantFloor = none)
    (call : Rule γ p (.live (.eval e :: .drop :: .leave :: .handler handlers vs :: k)
      vs m.enter) m.enter P (.drop :: .leave :: .handler handlers vs :: k) vs Q)
    (resumeCall : ∀ exit out word, heap γ out ∗ Q exit out word ∗ F ⊢
       wp p (resume (.drop :: .leave :: .handler handlers vs :: k) vs exit out) (w ++ word) Φ) :
    heap γ m ∗ P ∗ F ⊢ wp p (.live (.exec (.attempt (.block [.eval e]) handlers) :: k) vs m) w Φ := by
  have beginBlock : To p (.live (.exec (.attempt (.block [.eval e]) handlers) :: k) vs m)
      (.live (.eval e :: .drop :: .leave :: .handler handlers vs :: k) vs m.enter) :=
    Arguments.attempt.trans (Arguments.block.trans (Segment.one rfl rfl))
  apply beginBlock.wp
  refine BIBase.Entails.trans (sep_mono_left ?_) (call w Φ F resumeCall)
  exact heap.transport (fun _ _ h => h) runtime

end Theseus.Framework
