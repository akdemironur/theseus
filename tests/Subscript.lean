import Theseus.Logic

/-! Client-side use of the public subscript rule. The one-past negative
control concerns only the model. -/

open Theseus Theseus.Logic Theseus.Logic.Indexed

private def row : Block :=
  { storage := .auto, ty := some .int, size := 3, fill := .num 9, cells := ∅ }
private def storage : Memory := {blocks := #[none, some row]}
private def base : Addr := ⟨1,1⟩

private theorem last : Slot storage ⟨1,2⟩ row 0 .int .live (.num 9) :=
  ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩

example {p : Program} {ptr idx : Expr} {sub load : Info}
    (hp : Eval p ptr storage (.ptr base) storage)
    (hi : Eval p idx storage (.num 1) storage) :
    Eval p (.cast load "LValueToRValue" (.binary sub "[]" ptr idx)) storage (.num 9) storage :=
  eval_read (eval_subscript (j := 1) hp hi last rfl) last (by intro e; cases e)

example : storage.offset (.ptr base) 2 = .ok (.ptr ⟨1,3⟩) := rfl

example : binaryValue storage .int "[]" (.ptr base) (.num 2) =
    .error (.ub "out-of-bounds access") := rfl
