import Theseus.Library.RefArray.Methods
import Theseus.Library.RefArray.Exchange
import Theseus.Logic.OrdinaryEval

/-! Operands of the generic exchange. Both evaluation orders of the
literal subtraction and each call are covered. Each call returns a
slot reference and retires its own two parameter slots. -/
namespace Theseus.Library.RefArray
open Logic Logic.Indexed

variable {p : Program} {d : Template} {m : Memory} {s : Site} {pos other id : String}
  {j : Nat} {α : Type} {E : Element α} {x : α} {b : Block} {e : Expr}

theorem Source.last_eval (lo : 2 ≤ d.capacity) (hi : d.capacity < 2^31) :
    Eval p (lastIndex d pos other) m (.num (d.capacity-1 : Nat)) m := by
  let i := info pos .int
  have ok : binaryOp m i.ty "-" (.num d.capacity) (.num 1) =
      .ok (m,.num (d.capacity-1 : Nat)) := by
    change (arithmetic .int (d.capacity - (1 : Int))).bind (fun v => Except.ok (m,v)) = _
    rw [arithmetic_int (by unfold Fits; omega),Int.ofNat_sub (by omega)]
    rfl
  refine Eval.both (fun _ _ => rfl) (lit_eval _ hi) (lit_eval (j := 1) _ (by decide)) ?_ ?_
  · intro k vs
    change [applyBinary i "-" false k (.num 1 :: .num d.capacity :: vs) m] = _
    simp [applyBinary,operands,ok]
  · intro k vs
    change [applyBinary i "-" true k (.num d.capacity :: .num 1 :: vs) m] = _
    simp [applyBinary,operands,ok]

theorem Operations.call (ops : Operations p d) (h : Layout m d s)
    (name : m.lookup id = .ok (.loc s.loc)) (idx : Eval p e m (.num j) m)
    (bound : j < d.capacity) (room : m.blocks.size + 2 ≤ 2^31) :
    OrdinaryEval p (Source.slotCall d pos id e) m (.loc (s.addr j)) (Method.padded m 2) :=
  OrdinaryEval.call2 (Object.addressOf (Eval.var name) h.address) idx
    (fun order stack vs k hd phase => ops.slot h bound _ order stack vs k hd phase room)

theorem Operations.read (ops : Operations p d) (h : Layout m d s)
    (name : m.lookup id = .ok (.loc s.loc)) (idx : Eval p e m (.num j) m)
    (bound : j < d.capacity) (room : m.blocks.size + 2 ≤ 2^31)
    (cell : Cell m s E b j x) :
    OrdinaryEval p (Source.load pos d.ptr (Source.slotCall d pos id e))
      m (E.pointer x) (Method.padded m 2) :=
  OrdinaryEval.load (ops.call h name idx bound room)
    (Method.slot_pad cell) (by intro eq; cases eq)

end Theseus.Library.RefArray
