import Theseus.Applications.Seek.Traversal
import Theseus.Applications.Seek.Pointers

/-! Instantiate traversal for the raw pointers. The body writes one
pointer, never its pointee, and returns with exactly two retired slots. -/
namespace Theseus.Applications.Seek.Raw
open Library Library.Search
open Logic Logic.Indexed Logic.Iter

variable [labels : Labels]
variable {d : Template} {w : Window d} {m : Memory} {n : Names}
  {p : Program} {i count : Nat} {k : Code} {vs : Stack} {info : Info}
  {δ : Symbols} {order : List Nat} {stack : Stack} {xs : List Int}

abbrev localAt (w : Window d) (n : Names) (m : Memory) (i count : Nat) :=
  Method.padded (active w n m i) count

omit labels in
theorem current (inputs : Inputs w m) :
    Slot (localAt w n m i count) (it m) (PointerLocal.filled n.it d.elem (w.owner.addr i))
      0 d.ptr .live (.ptr (w.owner.addr i)) := by
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  apply Method.slot_pad
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,inputs.data.runtime⟩
  simp [active,stage,localFrame,it,Array.getElem?_push]

omit labels in
theorem last (inputs : Inputs w m) :
    Slot (localAt w n m i count) (stop m) (PointerLocal.filled n.stop d.elem (w.owner.addr w.last))
      0 d.ptr .live (.ptr (w.owner.addr w.last)) := by
  apply Method.slot_pad
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,inputs.data.runtime⟩
  simp only [active,stage,localFrame,stop,Array.getElem?_push,Array.size_push,↓reduceIte]

omit labels in
theorem name (fresh : n.Fresh) :
    (localAt w n m i count).lookup n.it = .ok (.loc (it m)) := by
  obtain ⟨_,_,_,_,_,ne⟩ := facts fresh
  simp [localAt,Method.padded,active,stage,localFrame,Memory.lookup,List.lookup,
    beq_eq_false_iff_ne.mpr ne]
  rfl

theorem read (inputs : Inputs w m) (fresh : n.Fresh) (site : String) :
    let mid := localAt w n m i count
    Eval p (Marked.raw d site n.it) mid (.ptr (w.owner.addr i)) mid :=
  eval_read (Eval.var (name fresh)) (current inputs) (by intro eq; cases eq)

theorem read_stop (inputs : Inputs w m) (site : String) :
    let mid := localAt w n m i count
    Eval p (Marked.raw d site n.stop) mid (.ptr (w.owner.addr w.last)) mid := by
  have found : (localAt w n m i count).lookup n.stop = .ok (.loc (stop m)) := by
    simp [localAt,Method.padded,active,stage,localFrame,Memory.lookup,List.lookup]
    rfl
  exact eval_read (Eval.var found) (last inputs) (by intro eq; cases eq)

omit labels in
theorem updated (inputs : Inputs w m) :
    put (localAt w n m i count) (it m) (PointerLocal.filled n.it d.elem (w.owner.addr i))
      (.ptr (w.owner.addr (i+1))) = localAt w n m (i+1) count := by
  have slot := current (n := n) (i := i) (count := 0) inputs
  unfold localAt
  rw [Method.put_pad (m := active w n m i) slot]
  simp [show m.blocks.size < m.blocks.size + 1 + 1 by omega,put,active,stage,localFrame,it,Array.setIfInBounds,Array.set_push,PointerLocal.filled]
  rfl

omit labels in
theorem active_inputs (inputs : Inputs w m) : Inputs w (localAt w n m i count) :=
  padInputs (inputs.transport (out := active w n m i) (fun _ lt => prior lt) inputs.data.runtime)

theorem increment (inputs : Inputs w m) (fresh : n.Fresh) (lt : i < w.last) :
    OrdinaryEval p (Marked.step d n .raw) (localAt w n m i count).enter (.loc (it m))
      (localAt w n m (i+1) count).enter := by
  intro k vs _
  let mid := localAt w n m i count
  have span : Span mid.enter (w.pos i) (w.pos w.last) :=
    ((active_inputs (n := n) (i := i) (count := count) inputs).data.transport
      (out := mid.enter) rfl inputs.data.runtime).span (Nat.le_of_lt lt) w.bounds.2
  have slot : Slot mid.enter (it m) (PointerLocal.filled n.it d.elem (w.owner.addr i))
      0 (.ptr w.owner.ty) .live (.ptr (w.owner.addr i)) := by
    rw [w.scalar]
    exact (current (n := n) (i := i) (count := count) inputs).transport rfl inputs.data.runtime
  have value : Eval p (cpp_select% (Framework.Part.operand (Marked.step d n .raw) 0)) mid.enter (.loc (it m)) mid.enter :=
    Eval.var (name (w := w) (i := i) (count := count) fresh)
  rw [← updated inputs]
  exact (span.increment lt value slot).1 k vs

theorem dictionary (inputs : Inputs w m) (fresh : n.Fresh) (space : m.blocks.size + 2 ≤ 2^31) :
    Operations p w n .raw m (active w n m) := by
  refine ⟨fun _ => size,fun _ _ lt => prior lt,fun _ => inputs.data.runtime,
    fun _ => bound fresh,fun _ _ => read inputs fresh _,?_,?_,?_,
    fun _ _ => start fresh inputs space,fun _ _ _ _ => leave⟩
  · intro i count le _ k vs _
    have live := (active_inputs (n := n) (i := i) (count := count) inputs).data
    exact live.ne (Nat.le_trans le w.bounds.2) w.bounds.2 rfl (fun _ _ => rfl)
      (read inputs fresh _) (read_stop inputs _) k vs
  · intro i count lt _ k vs _
    have live := (active_inputs (n := n) (i := i) (count := count) inputs).data
    exact (live.span (Nat.le_of_lt lt) w.bounds.2).dereference lt (read inputs fresh _) k vs
  · intro i count lt _
    exact ⟨_,increment inputs fresh lt⟩

theorem dispatch (checked : MatchesAt p d δ) (data : Suffix w m w.first xs)
    (hd : gather order stack = ([.loc w.base,.loc w.range],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke info (d.fn .raw) order :: k) stack m)
      (.live k (.num (w.first + seek w.key xs : Nat) :: vs) (Method.padded m 2)) := by
  have fresh := checked.shape.locals .raw
  exact (launch data.toInputs fresh (checked.search .raw) hd).trans
    ((dictionary data.toInputs fresh space).traverse data space phase)

end Theseus.Applications.Seek.Raw
