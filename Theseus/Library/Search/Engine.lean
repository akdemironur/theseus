import Theseus.Library.Search.Call

/-! An implementation supplies two local iterators, their update,
access and cleanup. The shared proof runs the actual imported loop
and returns the first absolute index with the exact storage cost. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed

def Mode.width : Mode → Nat
  | .raw => 2
  | .object => 4

def Mode.slots (mode : Mode) (key : Int) (xs : List Int) :=
  mode.width + mode.extra (tests key xs)

def Mode.room (mode : Mode) (n : Nat) := mode.width + mode.extra (4*n + 3)

theorem Mode.slots_le (mode : Mode) (key : Int) (xs : List Int) :
    mode.slots key xs ≤ mode.room xs.length := by
  cases mode
  · exact Nat.le_refl _
  · exact Nat.add_le_add_left (tests_bound key xs) _

variable {d : Template}

structure Engine (p : Program) (w : Window d) (n : Names) (mode : Mode) (m : Memory)
    (F : Nat → Memory) : Prop where
  size : ∀ i, (F i).blocks.size = m.blocks.size + mode.width
  prior : ∀ i j, j < m.blocks.size → (F i).blocks[j]? = m.blocks[j]?
  runtime : ∀ i, (F i).constantFloor = none
  bound : ∀ i, Bound w n (F i)
  read : ∀ i count, Eval p (resultPtr d n mode) (Method.padded (F i) count)
    (.ptr (w.owner.addr i)) (Method.padded (F i) count)
  more : ∀ i count, i ≤ w.last → (Method.padded (F i) count).blocks.size + mode.extra 2 ≤ 2^31 →
    Query p (Source.more d n mode) (Method.padded (F i) count)
      (boolean (i != w.last)) (Method.padded (Method.padded (F i) count) (mode.extra 2))
  current : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    Query p (Source.current d n mode) (Method.padded (F i) count)
      (.loc (w.owner.addr i)) (Method.padded (Method.padded (F i) count) (mode.extra 1))
  increment : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    ∃ v, Query p (Source.step d n mode) (Method.padded (F i) count).enter v
      (Method.padded (F (i+1)) (count + mode.extra 1)).enter
  start : ∀ k vs, To p (.live (entry d n mode k) vs (params w n m).enter)
    (.live (Traversal.code d n mode ++ tail d n mode k) vs (F w.first))
  leave : ∀ i count k vs, To p (.live (.leave :: k) vs (Method.padded (F i) count))
    (.live k vs (Method.padded (params w n m) (mode.width + count)))

namespace Engine
variable {w : Window d} {p : Program} {m : Memory} {n : Names} {mode : Mode}
  {F : Nat → Memory} {i count : Nat} {xs : List Int} {k : Code} {vs : Stack}

def invariant (w : Window d) (m : Memory) (F : Nat → Memory) (out : Memory)
    (i : Nat) (xs : List Int) :=
  Suffix w m i xs ∧ ∃ count, out = Method.padded (F i) count

theorem inputs (h : Engine p w n mode m F) (atStart : Suffix w m i xs) :
    Suffix w (Method.padded (F i) count) i xs :=
  (atStart.transport (h.prior i) (h.runtime i)).pad

private theorem body_step {mid out : Memory} {v : Value}
    (step : Query p (Source.step d n mode) mid.enter v out.enter) (phase : Object.Ordinary k) :
    To p (.live (.exec (Source.loopBody d n mode) :: k) vs mid) (.live k vs out) := by
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval (Source.step d n mode) :: .drop :: .leave :: k)
    vs mid.enter) rfl rfl ?_
  refine (step (.drop :: .leave :: k) vs phase).trans ?_
  refine To.step (u := .live (.leave :: k) vs out.enter) rfl rfl ?_
  exact Arguments.leave rfl

theorem traversal (h : Engine p w n mode m F) :
    Traversal p d n mode w.key (invariant w m F) := by
  constructor
  · rintro _ i xs ⟨suffix,c,rfl⟩ more
    exact ⟨suffix,c+more,Method.padded_add⟩
  · rintro _ i xs ⟨suffix,c,rfl⟩ space
    have length := suffix.length
    have check := h.more i c (by omega) space
    cases xs with
    | nil =>
      simp only [List.length_nil,Nat.add_zero] at length
      rw [show (i != w.last) = false by simp [length]] at check
      exact check
    | cons x xs =>
      rw [bne_iff_ne.mpr (Nat.ne_of_lt suffix.more)] at check
      exact check
  · rintro _ i x xs ⟨suffix,c,rfl⟩ space
    exact mismatch (h.inputs suffix) (h.bound i).pad (h.current i c suffix.more space)
  · rintro _ i x xs ⟨suffix,c,rfl⟩ space
    obtain ⟨v,step⟩ := h.increment i c suffix.more space
    refine ⟨_,⟨suffix.advance,c+mode.extra 1,rfl⟩,?_,fun k vs ordinary => body_step step ordinary⟩
    rw [Method.padded_size,Method.padded_size,h.size,h.size]
    omega

theorem execute (h : Engine p w n mode m F) (data : Suffix w m w.first xs)
    (space : m.blocks.size + mode.room xs.length ≤ 2^31) (phase : Object.Ordinary k) :
    To p (.live (entry d n mode k) vs (params w n m).enter)
      (.live k (.num (w.first + seek w.key xs : Nat) :: vs)
        (Method.padded m (mode.slots w.key xs))) := by
  have start : invariant w m F (F w.first) w.first xs := ⟨data,0,rfl⟩
  have room : (F w.first).blocks.size + mode.extra (4*xs.length+3) ≤ 2^31 := by
    rw [h.size,Nat.add_assoc]
    exact space
  obtain ⟨out,⟨done,count,rfl⟩,cost,steps⟩ :=
    h.traversal.run (k := tail d n mode k) (vs := vs) start room phase
  rw [Method.padded_size,h.size,h.size] at cost
  have slots : count = mode.extra (tests w.key xs) := Nat.add_left_cancel cost
  subst count
  refine (h.start k vs).trans (steps.trans ?_)
  refine (return_value (h.bound _).pad (h.inputs done) (h.read _ _)).trans ?_
  exact (h.leave _ _ _ _).trans finish_call

end Engine
end Theseus.Library.Search
