import ArrayAccess

namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {a : Item} {xs : Raw} {i j : Info}
  {d f : Addr} {test left right : Expr} {x y : Int}

/-- Both arms designate cells. The selected lvalue reaches the outer
load with the original operand stack and no change to memory. -/
theorem chosenLocation {hit : Bool}
    (check : Eval p test m (boolean hit) m)
    (arm : Eval p (if hit then left else right) m (.loc d) m) :
    Eval p (.cond i test left right) m (.loc d) m := by
  intro k vs
  have select : To p (.live (.choose i [.eval left] [.eval right] :: k) (boolean hit :: vs) m)
      (.live (.eval (if hit then left else right) :: k) vs m) := by
    cases hit
    · exact To.choose (b := false) rfl
    · exact To.choose (b := true) rfl
  refine To.step (u := .live (.eval test :: .choose i [.eval left] [.eval right] :: k) vs m)
    rfl rfl ?_
  exact (check _ _).trans (select.trans (arm k vs))

theorem chosenRead {b : Block} (P : Prop) [Decidable P]
    (check : Eval p test m (boolean (decide P)) m)
    (low : Slot m d b 0 .int .live (.num x)) (base : Slot m f b 0 .int .live (.num y))
    (yes : Eval p left m (.loc d) m) (no : Eval p right m (.loc f) m) :
    Eval p (.cast i "LValueToRValue" (.cond j test left right))
      m (.num (if P then x else y)) m := by
  by_cases h : P
  · rw [if_pos h]
    rw [decide_eq_true h] at check
    refine eval_read ?_ low (by intro eq; cases eq)
    exact chosenLocation (hit := true) check yes
  · rw [if_neg h]
    rw [decide_eq_false h] at check
    refine eval_read ?_ base (by intro eq; cases eq)
    exact chosenLocation (hit := false) check no

theorem observation (link : Header.Linked library p) (h : Image m a xs) :
    FieldEffect p current.name (site a).loc [] m m
      (.num (if 0 < a.model.1 then a.model.1 else a.model.2)) 1 := by
  intro i order stack k vs gathered phase room
  apply MethodBody.enter (inspect.link link) .none h.direct rfl rfl (.inl rfl) trivial gathered phase room
  apply MethodBody.ret
  refine chosenRead (0 < a.model.1) ?_ (Method.slot h.head) (Method.slot h.tail) ?_ ?_
  · refine Eval.binary (x := a.model.1) (y := 0) ?_ Eval.lit rfl rfl rfl rfl
    refine eval_read ?_ (Method.slot h.head) (by intro he; cases he)
    exact eval_subscript (projected (Method.slot h.head) rfl
      (h.receiver (arg := .none) trivial).project) (j := 0) Eval.lit (Method.slot h.head) rfl
  · exact eval_subscript (projected (Method.slot h.head) rfl
      (h.receiver (arg := .none) trivial).project) (j := 0) Eval.lit (Method.slot h.head) rfl
  · exact eval_subscript (projected (Method.slot h.head) rfl
      (h.receiver (arg := .none) trivial).project) (j := 1) Eval.lit (Method.slot h.tail) rfl

end Transfer.Array
