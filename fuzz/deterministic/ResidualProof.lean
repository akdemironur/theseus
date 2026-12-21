import Theseus.Framework.ResidualMode
import Theseus.Logic

/-! Use the actual residual transition at the reference callee's branch
    and at main's scope entry. Both are independent of generated constants. -/
noncomputable section
namespace Probe
open Theseus Theseus.Framework.Residual Theseus.Logic Theseus.Logic.Source

variable {p : Program} {qs : List Site} {rs : List Row} {q : Site} {ss : List Stmt}

/-- Preserve the scalar rule's live reference and both continuations.
    The dispatch step comes from this table's checked first row. -/
theorem branch {id : String} {n z r : Int} {e : Expr} {yes no : Stmt} {P : Prop}
    (built : specialize p qs = some rs)
    (site : qs[0]? = some q) (src : statement p q = some (.branch e yes no))
    (entry : rs[0]? = some (.test e [.exec yes] [.exec no]))
    (test : Test p (single id n) e P)
    (hit : P → Body p id n (yes :: ss) z r) (miss : ¬P → Body p id n (no :: ss) z r) :
    Body p id n (.branch e yes no :: ss) z r := by
  classical
  intro u k vs
  let tailK := ss.map Instr.exec ++ k
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  have path := (transition (unfoldRow built site src entry) p tailK vs (u.atValue n)).2
  refine To.compose path ?_
  change To p (.live (.eval e :: choice :: tailK) vs (u.atValue n)) _
  refine To.compose (test _ (u.valid n) (inferInstance : Decidable P) _ _) ?_
  by_cases h : P
  · rw [decide_eq_true h]
    exact To.compose (To.choose (b := true) rfl) (hit h u k vs)
  · rw [decide_eq_false h]
    exact To.compose (To.choose (b := false) rfl) (miss h u k vs)

/-- The caller owes the actual startup state and selected entry block. -/
theorem start {answer : Int} (built : specialize p qs = some rs)
    (init : initial p = .live [.exec (.block ss), .endCall "main" .int] [] {})
    (site : qs[0]? = some q) (src : statement p q = some (.block ss))
    (entry : rs[0]? = some (.enter (ss.map Instr.exec)))
    (body : Main p (Memory.enter {}) ss answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [init]
  exact applyRow built site src entry (body γ)

end Probe
end
