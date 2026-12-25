import Theseus.Library.Search.Expressions

/-! The key can be read before the operand call or after it returns.
The return of operator* is an lvalue. Load the cell only after that
invocation and its private receiver have completed. -/
namespace Theseus.Library.Search
open Logic Logic.Iter Logic.Indexed CoreLife

variable {d : Template} {w : Window d} {p : Program} {m out : Memory} {n : Names}
  {i : Nat} {x y : Int} {xs : List Int} {mode : Mode} {extra : Nat}
  {info : Info} {l r : Expr} {a : Addr} {b : Block} {g : Nat} {t : Ty}

theorem Inputs.pad (h : Inputs w m) : Inputs w (Method.padded m extra) :=
  h.transport (fun _ lt => Object.holes_at lt extra) h.data.runtime

theorem Suffix.pad (h : Suffix w m i xs) : Suffix w (Method.padded m extra) i xs :=
  h.transport (fun _ lt => Object.holes_at lt extra) h.data.runtime

theorem Query.read (h : Query p l m (.loc a) out) (slot : Slot out a b g t .live (.num x)) :
    Query p (.cast info "LValueToRValue" l) m (.num x) out :=
  OrdinaryEval.load h slot (by intro eq; cases eq)

theorem Query.compare (first : Query p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (flat : ∀ term, ¬Theseus.Scalar.Form p r term) :
    Query p (.binary info "!=" l r) m (boolean (x != y)) out :=
  OrdinaryEval.unequal first key later plan flat

theorem mismatch (h : Suffix w m i (x::xs)) (bound : Bound w n m)
    (current : Query p (Source.current d n mode) m (.loc (w.owner.addr i))
      (Method.padded m (mode.extra 1))) :
    Query p (Source.mismatch d n mode) m (boolean (x != w.key)) (Method.padded m (mode.extra 1)) := by
  obtain ⟨_,slot⟩ := h.head
  refine Query.compare (current.read (Method.slot_pad slot)) (bound.key h.toInputs _)
    (bound.pad.key h.toInputs.pad _) rfl ?_
  intro term form
  cases form with
  | cast _ _ inside => cases inside

end Theseus.Library.Search
