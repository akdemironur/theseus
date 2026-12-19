import Theseus.Library.RefArray.Call

/-! Symbolic execution of the one generic algorithm body against the
method dictionary. Neither a concrete capacity nor an element layout
is exposed to this proof. No Tracked object is copied or destroyed. -/
namespace Theseus.Library.RefArray
open Logic Logic.Indexed

variable {p : Program} {d : Template} {m : Memory} {s : Site} {δ : Symbols}
  {α : Type} {E : Element α} {x y : α} {n : Nat} {b : Block} {u : Addr}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

namespace Call

theorem save (ops : Operations p d) (h : Layout m d s) (fresh : δ.Fresh)
    (left : Cell m s E b 0 x) (room : m.blocks.size + 3 ≤ 2^31)
    (phase : Object.Ordinary k) :
    To p (.live (.exec (Source.save d δ) :: k) vs (params m s δ).enter)
      (.live k vs (stage m s δ (temp d δ (E.loc x)) 2)) := by
  have lt := h.storage.bound
  have pos := h.size ▸ h.storage.positive
  refine PointerLocal.delayed_declare (m := params m s δ) (n := 2)
    (by change m.blocks.size < 2^31; omega) (by change m.blocks.size ≠ 0; omega) ?_ phase
  let B := PointerLocal.reserved δ.tmp d.type
  have bound : (stage m s δ B 0).blocks.size + 2 ≤ 2^31 := by rw [stage_size]; omega
  exact ops.read (m := stage m s δ B 0) (E := E) (x := x) (placed h) (argument fresh)
    (Source.lit_eval (j := 0) _ (by decide)) pos bound (cell left)

theorem minus (lo : 2 ≤ d.capacity) (hi : d.capacity < 2^31)
    (idx : n+1 = d.capacity) (pos other : String) :
    Eval p (Source.lastIndex d pos other) m (.num n) m := by
  have h := Source.last_eval (p := p) (m := m) (pos := pos) (other := other) lo hi
  rwa [show d.capacity-1 = n by omega] at h

theorem write_first (ops : Operations p d) (h : Layout m d s) (fresh : δ.Fresh)
    (cap : 2 ≤ d.capacity ∧ d.capacity < 2^31)
    (idx : n+1 = d.capacity) (edges : Endpoints m s E b n x y)
    (room : m.blocks.size + 7 ≤ 2^31) :
    OrdinaryEval p (Source.first d δ) (stage m s δ (temp d δ u) 2) (.loc s.base)
      (stage (put m s.base b (E.pointer y)) s δ (temp d δ u) 6) := by
  let B := temp d δ u
  have capLo := cap.1
  have small : (stage m s δ B 2).blocks.size + 2 ≤ 2^31 := by rw [stage_size]; omega
  have rest : (stage m s δ B 4).blocks.size + 2 ≤ 2^31 := by rw [stage_size]; omega
  have read := ops.read (E := E) (x := y) (pos := "20:17") (placed h) (argument fresh)
    (minus cap.1 cap.2 idx "20:24" "20:28") (by omega) small (cell edges.last)
  have write := ops.call (pos := "20:5") (placed h) (argument fresh)
    (Source.lit_eval (j := 0) "20:12" (by decide)) (by omega) rest
  rw [pad] at read write
  rw [Site.base,← commute edges.first]
  exact OrdinaryEval.assign read write (cell edges.first)

theorem write_last (ops : Operations p d) (h : Layout m d s) (fresh : δ.Fresh)
    (cap : 2 ≤ d.capacity ∧ d.capacity < 2^31)
    (idx : n+1 = d.capacity) (right : Cell m s E b n y)
    (room : m.blocks.size + 9 ≤ 2^31) :
    OrdinaryEval p (Source.last d δ) (stage m s δ (temp d δ u) 6) (.loc (s.addr n))
      (stage (put m (s.addr n) b (.ptr u)) s δ (temp d δ u) 8) := by
  have lt := h.storage.bound
  let B := temp d δ u
  have small : (stage m s δ B 6).blocks.size + 2 ≤ 2^31 := by rw [stage_size]; omega
  have read : Eval p (Source.load "21:21" d.ptr (Source.var "21:21" δ.tmp d.ptr))
      (stage m s δ B 6) (.ptr u) (stage m s δ B 6) :=
    PointerLocal.delayed_read (m := params m s δ) (by change m.blocks.size ≠ 0; omega) h.runtime
  have write := ops.call (pos := "21:5") (placed h) (argument fresh)
    (minus cap.1 cap.2 idx "21:12" "21:16") (by omega) small
  rw [pad] at write
  rw [← commute right]
  exact OrdinaryEval.assign (.plain read) write (cell right)

end Call

theorem algorithm (ops : Operations p d) (fresh : δ.Fresh)
    (cap : 2 ≤ d.capacity ∧ d.capacity < 2^31)
    (code : p.funcs.find? (·.name == d.exchangeFn) = some (Source.exchange d δ))
    (h : Layout m d s) (idx : n+1 = d.capacity) (edges : Endpoints m s E b n x y)
    (hd : gather order stack = ([.loc s.loc],vs)) (phase : Object.Ordinary k)
    (room : m.blocks.size + 9 ≤ 2^31) :
    To p (.live (.invoke i d.exchangeFn order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (swapped m s E b n x y) 9)) := by
  refine (Call.launch h fresh code hd).trans ?_
  unfold Call.entry
  refine (Call.save (k := .exec (.eval (Source.first d δ)) :: .exec (.eval (Source.last d δ)) ::
    .leave :: .endCall d.exchangeFn .void :: k) ops h fresh edges.first (by omega) phase).trans ?_
  refine ((Call.write_first ops h fresh cap idx edges (by omega)).discard
    (k := .exec (.eval (Source.last d δ)) :: .leave :: .endCall d.exchangeFn .void :: k) phase).trans ?_
  have effect : Changes m (put m s.base b (E.pointer y)) 0 s.writes :=
    Changes.write edges.first _ rfl
  have right := Slot.same_block edges.first edges.last rfl edges.different
  refine ((Call.write_last (E := E) (y := y) ops (h.preserve effect) fresh cap idx right
    (by rw [effect.size]; omega)).discard
    (k := .leave :: .endCall d.exchangeFn .void :: k) phase).trans ?_
  exact Call.finish

end Theseus.Library.RefArray
