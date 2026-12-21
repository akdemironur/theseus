import Theseus.Framework.FiniteLink

/-! A client can be proved for a formal program and a single public
    statement. Installation validates that statement at the actual
    dispatcher with no initializer prefix or additional definitions. -/
namespace Theseus.Framework.Finite
open Logic

variable {S A : Type} {m : Model S A} {h p : Program} {answer : Int} {entry : Stmt}

def mainFn (body : Stmt) : Func := ⟨"main",[],.int,body,false⟩

structure ExactEntry (h p : Program) (body : Stmt) : Prop where
  functions : p.funcs = h.funcs ++ [mainFn body]
  unique : p.funcs.filter (·.name == "main") = [mainFn body]
  dispatch : initial p = .live [.exec body, .endCall "main" .int] [] {}

theorem Certified.project (full : Covers m h) (ln : Header.Linked h p)
    (selected : ExactEntry h p entry)
    (library : ∀ {q : Program}, Header.Linked h q → Provider m q)
    (client : ∀ {q : Program},
      initial q = .live [.exec entry, .endCall "main" .int] [] {} →
      Interface m q → VerifiedMain q (· = answer) (fun _ => False)) :
    Certified m h p answer :=
  Certified.link full ln library (client selected.dispatch)

macro "cpp_finite_link " lib:term:arg " with " client:term:arg " entry " stmt:term:arg : tactic =>
  `(tactic| exact Certified.project (entry := $stmt) (by unfold Covers; decide +kernel)
      (by constructor <;> first | rfl | decide +kernel)
      (by constructor <;> rfl) @$lib @$client)

end Theseus.Framework.Finite
