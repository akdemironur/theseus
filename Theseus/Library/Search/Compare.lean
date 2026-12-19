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
    Query p (.cast info "LValueToRValue" l) m (.num x) out := by
  intro k vs phase
  refine To.step (u := .live (.eval l :: .cast info "LValueToRValue" :: k) vs m) rfl rfl ?_
  refine (h (.cast info "LValueToRValue" :: k) vs phase).trans (Segment.one ?_ rfl)
  change [applyCast info "LValueToRValue" k (.loc a :: vs) out] = _
  have read : castValue out info.ty "LValueToRValue" (.loc a) = .ok (.num x) :=
    slot.load (by intro eq; cases eq)
  simp [applyCast,pop,read,Bind.bind,Except.bind,checked]
  rfl

theorem Query.compare (first : Query p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (flat : ∀ term, ¬Theseus.Scalar.Form p r term) :
    Query p (.binary info "!=" l r) m (boolean (x != y)) out := by
  intro k vs phase
  have compute : binaryOp out info.ty "!=" (.num x) (.num y) =
      .ok (out,boolean (x != y)) := rfl
  have missing : callTree? (.binary info "!=" l r) = none := by
    simp [callTree?,plan]
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u hu
  cases hu with
  | binary choice =>
    have ordinary : binaryCode info "!=" l r = [.eval l,.eval r,.binary info "!=" false] := by
      change ordinaryCode info "!=" l r = _
      simp [ordinaryCode,missing]
    rw [← plan_iff.mp choice,ordinary]
    refine (first (.eval r :: .binary info "!=" false :: k) vs phase).trans
      ((later _ _).trans (Segment.one ?_ rfl))
    change [applyBinary info "!=" false k (.num y :: .num x :: vs) out] = _
    simp [applyBinary,operands,compute]
  | rightFirst =>
    refine (key _ _).trans ((first (.binary info "!=" true :: k) (.num y :: vs) phase).trans
      (Segment.one ?_ rfl))
    change [applyBinary info "!=" true k (.num x :: .num y :: vs) out] = _
    simp [applyBinary,operands,compute]
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [missing] at ht; contradiction
  | scalarOrder _ reg _ =>
    cases reg.2.1 with
    | binary _ _ _ right => exact (flat _ right).elim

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
