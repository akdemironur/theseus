import Theseus.Library.Reverse.Local

/-! One iteration of the translated reverse loop. The temporary is named
before its initializer executes and retired only after the increment. -/

namespace Theseus.Library.Reverse

open Logic Logic.Indexed

variable {s : Source} {p : Program} {m : Memory} {v : Vars} {i n g : Nat}
  {bi bn b : Block} {xs ys : List Int} {x y : Int}

private theorem enter_slot {a : Addr} {ty : Ty} {w : Value}
    (h : Slot m a b g ty .live w) : Slot m.enter a b g ty .live w := by
  refine h.transport rfl ?_
  simpa [Memory.constantFloor, Memory.enter] using h.runtime

theorem At.enter (h : At s m v i n bi bn) : At s m.enter v i n bi bn := by
  obtain ⟨bp,ptr⟩ := h.pointer
  exact ⟨h.dataName,h.nName,h.iName,⟨bp,enter_slot ptr⟩,
    enter_slot h.right,enter_slot h.left,h.apart,h.fresh⟩

private theorem apart_put {a d : Addr} {ty : Ty} {c : Block} {w z : Value}
    (h : Slot m a b g ty .live w) (ne : d.block ≠ a.block) :
    Slot (put m d c z) a b g ty .live w :=
  h.transport (by simp [put,ne]) h.runtime

private theorem At.decreased (h : At s m v i n bi bn) :
    At s (put m v.n bn (.num ↑(n-1))) v i (n-1) bi (written bn v.n ↑(n-1)) := by
  obtain ⟨bp,ptr⟩ := h.pointer
  have apart := h.apart
  simp at apart
  exact ⟨h.dataName,h.nName,h.iName,⟨bp,apart_put ptr (Ne.symm apart.1.1)⟩,
    h.right.after trivial,apart_put h.left apart.2.1.1,h.apart,h.fresh⟩

private theorem At.store {j : Nat} {z : Value} (h : At s m v i n bi bn) :
    At s (put m (v.loc j) b z) v i n bi bn := by
  obtain ⟨bp,ptr⟩ := h.pointer
  have apart := h.apart
  simp at apart
  exact ⟨h.dataName,h.nName,h.iName,⟨bp,apart_put ptr (Ne.symm apart.1.2.2)⟩,
    apart_put h.right (Ne.symm apart.2.1.2),apart_put h.left (Ne.symm apart.2.2),
    h.apart,h.fresh⟩

private theorem right_preserved {j : Nat}
    (rhs : Slot m (v.loc j) b g .int .live (.num y)) (ne : i < j) :
    Slot (put m (v.loc i) b (.num y)) (v.loc j) (written b (v.loc i) y) g .int .live (.num y) := by
  have lt : v.base.block < m.blocks.size := (Array.getElem?_eq_some_iff.mp rhs.present).choose
  refine ⟨rhs.nz, by simp [put,Vars.loc,lt,written], rhs.bound,rhs.ty,rhs.gen,rhs.state,?_,
    rhs.shape,rhs.runtime⟩
  have distinct : (v.loc i).index ≠ (v.loc j).index := by unfold Vars.loc; simp; omega
  simp [written,Std.TreeMap.getD_insert,distinct,rhs.stored]

/-- Both stores in the source body, including the right-hand value read
from the fresh temporary. The intermediate array retains the right endpoint. -/
private theorem swap {j : Nat} (h : At s m v i j bi bn)
    (lhs : Slot m (v.loc i) b g .int .live (.num x))
    (rhs : Slot m (v.loc j) b g .int .live (.num y)) (scalar : b.elements = none)
    (ne : i < j) :
    let t := initialized s.tmpId x
    let m' := put m (v.loc i) b (.num y)
    let m'' := put m' (v.loc j) (written b (v.loc i) y) (.num x)
    Exec p s.first (localMem m s.tmpId t) (localMem m' s.tmpId t) ∧
    Exec p s.second (localMem m' s.tmpId t) (localMem m'' s.tmpId t) := by
  intro t m' m''
  have next : At s m' v i j bi bn := h.store
  have kept := right_preserved rhs ne
  constructor
  · have step := (h.temp t).first (p := p)
      (local_preserves _ _ lhs) (local_preserves _ _ rhs) scalar
    rw [put_local lhs] at step
    exact step
  · have step := (next.temp t).second (p := p) (local_lookup m' _ t)
      (local_slot _ _ next.nz next.left.runtime) (local_preserves _ _ kept) scalar
    rw [put_local kept] at step
    exact step

theorem exec_body (h : At s m v i n bi bn) (room : m.blocks.size < 2^31)
    (inv : Invariant xs ys i n) (limit : xs.length ≤ 2147483647) (active : 0 < variant i n)
    (lhs : Slot m (v.loc i) b g .int .live (.num x))
    (rhs : Slot m (v.loc (n-1)) b g .int .live (.num y)) (scalar : b.elements = none) :
    Exec p s.body m (after m v i n bi bn b x y) := by
  have bounds := inv.bounds
  have ne := (inv.step active).1
  have apart := h.apart
  simp at apart
  let m₁ := put m v.n bn (.num ↑(n-1))
  let m₂ := put m₁ (v.loc i) b (.num y)
  let m₃ := put m₂ (v.loc (n-1)) (written b (v.loc i) y) (.num x)
  let t := initialized s.tmpId x
  have h₁ := h.decreased
  have h₂ : At s m₂ v i (n-1) bi (written bn v.n ↑(n-1)) := h₁.store
  have h₃ : At s m₃ v i (n-1) bi (written bn v.n ↑(n-1)) := h₂.store
  have left : Slot m₁ (v.loc i) b g .int .live (.num x) := apart_put lhs apart.2.1.2
  have right : Slot m₁ (v.loc (n-1)) b g .int .live (.num y) := apart_put rhs apart.2.1.2
  have dec : Exec p s.decrease m.enter m₁.enter := h.enter.decrease (by omega)
  have save := h₁.save (p := p) (by simpa [put] using room) left scalar
  obtain ⟨first,second⟩ := swap (p := p) h₁ left right scalar ne
  have inc := (h₃.temp t).increase (p := p) (by omega)
  rw [put_local h₃.left] at inc
  intro k vs
  refine Arguments.block.trans ?_
  refine (dec _ _).trans ((save _ _).trans ((first _ _).trans ((second _ _).trans ((inc _ _).trans ?_))))
  let out := put m₃ v.i bi (.num ↑(i+1))
  have clean : (localMem out s.tmpId t).actions = [] := by
    simp [Memory.actions,localMem,Memory.interleaveExits]
  change To p (.live (.leave :: k) vs (localMem out s.tmpId (initialized s.tmpId x)))
    (.live k vs {out with blocks := out.blocks.push none})
  rw [← local_leave out s.tmpId x]
  exact To.leave clean

end Theseus.Library.Reverse
