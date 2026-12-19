import Theseus.Library.Search.Syntax
import Theseus.Library.Padding
import Theseus.Logic.ManyRules

/-! Both imported loops use the same induction over the still-unseen
suffix. The end test short-circuits before dereference. Every successful
advance consumes exactly one element of the mathematical suffix. -/
namespace Theseus.Library.Search
open Logic

def Mode.extra : Mode → Nat → Nat
  | .raw, _ => 0
  | .object, n => n

/-- Slots for two calls in inequality, a dereference if not at end,
and an increment only on a mismatch. -/
def tests (key : Int) : List Int → Nat
  | [] => 2
  | x :: xs => if x = key then 3 else 4 + tests key xs

theorem tests_bound (key : Int) (xs : List Int) : tests key xs ≤ 4 * xs.length + 3 := by
  induction xs with
  | nil => simp [tests]
  | cons x xs ih => rw [tests,List.length_cons]; split <;> omega

theorem tests_seek (key : Int) (xs : List Int) :
    tests key xs = 4 * seek key xs + (if seek key xs = xs.length then 2 else 3) := by
  induction xs with
  | nil => simp [tests,seek]
  | cons x xs ih =>
    by_cases h : x = key
    · simp [h,tests,seek]
    · simp only [tests,seek,h,↓reduceIte,List.length_cons,ih]
      split <;> split <;> omega

def Query (p : Program) (e : Expr) (m : Memory) (v : Value) (out : Memory) :=
  ∀ k vs, Object.Ordinary k →
    To p (.live (.eval e :: k) vs m) (.live k (v :: vs) out)

structure Traversal (p : Program) (d : Template) (n : Names) (mode : Mode) (key : Int)
    (I : Memory → Nat → List Int → Prop) : Prop where
  pad : ∀ {m i xs}, I m i xs → ∀ count, I (Method.padded m count) i xs
  more : ∀ {m i xs}, I m i xs → m.blocks.size + mode.extra 2 ≤ 2^31 →
    Query p (Source.more d n mode) m (boolean (!xs.isEmpty)) (Method.padded m (mode.extra 2))
  compare : ∀ {m i x xs}, I m i (x::xs) → m.blocks.size + mode.extra 1 ≤ 2^31 →
    Query p (Source.mismatch d n mode) m (boolean (x != key)) (Method.padded m (mode.extra 1))
  move : ∀ {m i x xs}, I m i (x::xs) → m.blocks.size + mode.extra 1 ≤ 2^31 →
    ∃ out, I out (i+1) xs ∧ out.blocks.size = m.blocks.size + mode.extra 1 ∧
      ∀ k vs, Object.Ordinary k →
        To p (.live (.exec (Source.loopBody d n mode) :: k) vs m) (.live k vs out)

namespace Traversal

variable {p : Program} {d : Template} {n : Names} {mode : Mode} {key x : Int}
  {I : Memory → Nat → List Int → Prop} {i : Nat} {xs : List Int}
  {m : Memory} {k : Code} {vs : Stack}

private theorem at_end (ops : Traversal p d n mode key I) (h : I m i [])
    (room : m.blocks.size + mode.extra 2 ≤ 2^31) :
    Query p (Source.test d n mode) m (boolean false) (Method.padded m (mode.extra 2)) := by
  intro k vs phase
  let branch := Instr.choose (Source.info (Source.line mode ++ "12") .bool)
    [.eval (Source.mismatch d n mode)] [.push (.num 0)]
  refine To.step (u := .live (.eval (Source.more d n mode) :: branch :: k) vs m) rfl rfl ?_
  refine (ops.more h room (branch :: k) vs phase).trans ?_
  exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

private theorem before_end (ops : Traversal p d n mode key I) (h : I m i (x::xs))
    (room : m.blocks.size + mode.extra 3 ≤ 2^31) :
    Query p (Source.test d n mode) m (boolean (x != key)) (Method.padded m (mode.extra 3)) := by
  intro k vs phase
  let branch := Instr.choose (Source.info (Source.line mode ++ "12") .bool)
    [.eval (Source.mismatch d n mode)] [.push (.num 0)]
  refine To.step (u := .live (.eval (Source.more d n mode) :: branch :: k) vs m) rfl rfl ?_
  have space : m.blocks.size + mode.extra 2 ≤ 2^31 := by
    cases mode <;> simp only [Mode.extra] at * <;> omega
  refine (ops.more h space (branch :: k) vs phase).trans ((To.choose (b := true) rfl).trans ?_)
  have next := ops.pad h (mode.extra 2)
  have eq : mode.extra 3 = mode.extra 2 + mode.extra 1 := by cases mode <;> rfl
  rw [eq,← Method.padded_add]
  exact ops.compare next (by rw [Method.padded_size]; omega) _ _ phase

abbrev code (d : Template) (n : Names) (mode : Mode) :=
  loopTest (Source.test d n mode) (Source.loopBody d n mode) .skip

abbrev branch (d : Template) (n : Names) (mode : Mode) (k : Code) : Code :=
  .choose (Source.test d n mode).info (loopBody (Source.test d n mode) (Source.loopBody d n mode) .skip) [] :: k

theorem run (ops : Traversal p d n mode key I) (h : I m i xs)
    (room : m.blocks.size + mode.extra (4 * xs.length + 3) ≤ 2^31)
    (phase : Object.Ordinary k) :
    ∃ out, I out (i + seek key xs) (xs.drop (seek key xs)) ∧
      out.blocks.size = m.blocks.size + mode.extra (tests key xs) ∧
      To p (.live (code d n mode ++ k) vs m) (.live k vs out) := by
  induction xs generalizing m i with
  | nil =>
    have space : m.blocks.size + mode.extra 2 ≤ 2^31 := by
      cases mode <;> simp only [Mode.extra,List.length_nil] at room ⊢ <;> omega
    refine ⟨_,ops.pad h (mode.extra 2),Method.padded_size,?_⟩
    exact (ops.at_end h space (branch d n mode k) vs phase).trans (To.choose (b := false) rfl)
  | cons x xs ih =>
    rw [List.length_cons] at room
    have space : m.blocks.size + mode.extra 3 ≤ 2^31 := by
      cases mode <;> simp only [Mode.extra] at room ⊢ <;> omega
    have next := ops.pad h (mode.extra 3)
    have check := ops.before_end h space
    by_cases eq : x = key
    · subst x
      simp only [seek,tests,↓reduceIte,Nat.add_zero,List.drop_zero] at *
      refine ⟨_,next,Method.padded_size,?_⟩
      simp only [bne_self_eq_false] at check
      exact (check (branch d n mode k) vs phase).trans (To.choose (b := false) rfl)
    · have extra : (Method.padded m (mode.extra 3)).blocks.size + mode.extra 1 ≤ 2^31 := by
        rw [Method.padded_size]
        cases mode <;> simp only [Mode.extra] at room ⊢ <;> omega
      obtain ⟨mid,advanced,size,go⟩ := ops.move next extra
      rw [Method.padded_size] at size
      have rest : mid.blocks.size + mode.extra (4 * xs.length + 3) ≤ 2^31 := by
        cases mode <;> simp only [Mode.extra] at room size ⊢ <;> omega
      obtain ⟨out,finished,cost,tail⟩ := ih advanced rest
      simp only [seek,tests,eq,↓reduceIte,List.drop_succ_cons]
      rw [show i + (seek key xs + 1) = i+1 + seek key xs by omega]
      refine ⟨out,finished,?_,?_⟩
      · cases mode <;> simp only [Mode.extra] at cost size ⊢ <;> omega
      rw [bne_iff_ne.mpr eq] at check
      refine (check (branch d n mode k) vs phase).trans ((To.choose (b := true) rfl).trans ?_)
      refine (go (.again (Source.test d n mode) (Source.loopBody d n mode) .skip :: k) vs phase).trans ?_
      refine To.step (u := .live (.exec .skip :: code d n mode ++ k) vs mid) rfl rfl ?_
      exact (Exec.skip _ _).trans tail

end Traversal
end Theseus.Library.Search
