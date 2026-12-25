import Theseus.Framework.CostedWhile
import Theseus.Framework.AlgorithmFrame
import Theseus.Logic.ManyRules

/-! The equality proof includes *both* orders of the key load and
iterator dereference. In one order the key is evaluated after a retired
receiver has been appended. No choice of operand order is supplied by
the count invariant. -/
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Iter Logic.Indexed CoreLife

variable {p : Program} {d : Dict} {w : Range d} {m out : Memory} {i n paid : Nat} {c : Block}
  {k : Code} {vs : Stack} {xs : List Int} {x y : Int}

theorem Operations.compare (ops : Operations p d) (ok : Accepted p d)
    (h : Suffix w m i (x::xs) c)
    (room : m.blocks.size + 2 + paid + d.mode.extra 1 ≤ 2^31) :
    d.compareHole.Run p (state w m n paid).enter (boolean (x == w.key))
      (state w m n (paid + d.mode.extra 1)).enter := by
  let a := d.mode.extra 1
  let mid := (state w m n paid).enter
  have bind : Bound w mid := ok.bound.enter
  have ready : Ready w mid i c := h.toReady.insideFrame.enter
  have space : mid.blocks.size + a ≤ 2^31 := by
    change (state w m n paid).blocks.size + a ≤ 2^31
    rw [size]
    exact room
  have access := ops.current ready bind h.more space
  obtain ⟨b,slot⟩ := h.head
  have cell : Slot mid (w.owner.addr i) b w.owner.generation d.elem .live (.num x) :=
    slot.transport (prior h.span.firstValid.live.bound) slot.runtime
  have eq : Method.padded mid a = (state w m n (paid+a)).enter :=
    congrArg Memory.enter Method.padded_add
  change d.compareHole.Run p mid _ (state w m n (paid+a)).enter
  rw [← eq]
  refine ⟨Guard.compareBoth (access.eval.load (Method.slot_pad cell) (by simp)) (ok.key h.toReady)
    (by rw [eq]; exact ok.key h.toReady) rfl rfl rfl ?_,access.cost⟩
  intro _ binary
  cases binary with
  | binary _ _ form _ =>
    cases form with
    | cast _ _ sub =>
      change Theseus.Scalar.Form p d.current _ at sub
      unfold Dict.current at sub
      cases mode : d.mode <;> rw [mode] at sub
      · cases sub
      · cases sub with | invoke _ _ receiver => cases receiver

def delta (x key : Int) : Nat := if x = key then 1 else 0

theorem Operations.branch (ops : Operations p d) (ok : Accepted p d)
    (h : Suffix w m i (x::xs) c) (safe : Fits ((n : Int)+1))
    (room : m.blocks.size + 2 + paid + d.mode.extra 1 ≤ 2^31) (phase : Object.Ordinary k) :
    To p (.live (.exec (.branch d.compare d.hit .skip) :: k) vs (state w m n paid).enter)
      (.live k vs (state w m (n + delta x w.key) (paid + d.mode.extra 1)).enter) := by
  let choice := Instr.choose d.compare.info [.exec d.hit] [.exec .skip]
  refine To.step (u := .live (.eval d.compare :: choice :: k) vs
    (state w m n paid).enter) rfl rfl ?_
  refine ((ops.compare (n := n) ok h room).eval (choice :: k) vs phase).trans ?_
  by_cases hit : x = w.key
  · simp only [delta,hit,beq_self_eq_true,↓reduceIte]
    refine (To.choose (b := true) rfl).trans (Arguments.block.trans ?_)
    exact ((h.increment (p := p) (paid := paid + d.mode.extra 1) safe).eval.discard (k := .leave :: k) (vs := vs) phase).trans
      (Arguments.leave rfl)
  · simp only [delta,beq_eq_false_iff_ne.mpr hit,hit,↓reduceIte,Nat.add_zero]
    exact (To.choose (b := false) rfl).trans (Exec.skip _ _)

theorem Operations.body (ops : Operations p d) (ok : Accepted p d)
    (h : Suffix w m i (x::xs) c) (safe : Fits ((n : Int)+1))
    (room : m.blocks.size + 2 + paid + d.mode.extra 1 + d.mode.extra 1 ≤ 2^31)
    (phase : Object.Ordinary k) :
    To p (.live (.exec d.body :: k) vs (state w m n paid))
      (.live k vs (state w (moved w m i c) (n + delta x w.key)
        (paid + d.mode.extra 1 + d.mode.extra 1))) := by
  let k' := Instr.exec (.eval d.step) :: .leave :: k
  let mid := state w m (n + delta x w.key) (paid + d.mode.extra 1)
  have bound : Bound w mid.enter := ok.bound.enter
  have ready : Ready w mid.enter i c := h.toReady.insideFrame.enter
  have space : mid.enter.blocks.size + d.mode.extra 1 ≤ 2^31 := by
    change mid.blocks.size + d.mode.extra 1 ≤ 2^31
    unfold mid
    rw [size]
    omega
  refine Arguments.block.trans ((ops.branch (k := k') ok h safe (by omega) phase).trans ?_)
  have run := ops.advance ready bound h.more space
  refine (run.eval.discard (k := .leave :: k) (vs := vs) phase).trans ?_
  have eq : Method.padded (moved w mid.enter i c) (d.mode.extra 1) =
      (state w (moved w m i c) (n + delta x w.key)
        (paid + d.mode.extra 1 + d.mode.extra 1)).enter := by
    change (Method.padded (moved w mid i c) (d.mode.extra 1)).enter = _
    unfold mid
    rw [h.write_cursor]
    exact congrArg Memory.enter Method.padded_add
  rw [eq]
  exact Arguments.leave rfl

end Theseus.Framework.Algorithm.Count
