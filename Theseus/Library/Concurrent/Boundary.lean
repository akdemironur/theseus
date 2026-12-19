import Theseus.Library.Concurrent.Contract

/-! A certified segment can be suspended before any instruction. In
particular it cannot pass a terminal diagnostic on its way to a live
return boundary. -/
namespace Theseus.Library.Concurrent
open Logic

variable {p : Program} {b : State} {k ks : Code} {vs us : Stack} {m out : Memory}
  {i : Instr} {v : Value}

theorem terminal_excluded {o : Outcome} : ¬To p (.final o) (.live k vs m) := by
  intro path; cases path

theorem finish_excluded : ¬To p (Theseus.finish vs) (.live k us m) := by
  unfold Theseus.finish
  split <;> exact terminal_excluded

theorem boundary (path : To p (.live [] vs m) (.live k us out)) :
    k = [] ∧ vs = us ∧ m = out := by
  unfold To at path
  generalize h : ([] : Word) = ev at path
  cases path with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | next _ tail =>
    have empty := List.append_eq_nil_iff.mp h.symm
    exact False.elim (finish_excluded (empty.2 ▸ tail _ .finish))

theorem onward (path : To p (.live (i :: ks) vs m) (.live [] us out))
    (step : Step p .all (.live (i :: ks) vs m) b) :
    To p b (.live [] us out) := by
  unfold To at path
  generalize h : ([] : Word) = ev at path
  cases path with
  | next _ tail =>
    have empty := List.append_eq_nil_iff.mp h.symm
    rw [empty.2] at tail
    exact tail b step

theorem live_segment {s : State} (path : To p s (.live [] us out)) :
    s = .live [] us out ∨ ∃ i k vs m, s = .live (i :: k) vs m := by
  cases s with
  | final => exact False.elim (terminal_excluded path)
  | live k vs m =>
    cases k with
    | nil =>
      obtain ⟨_,rfl,rfl⟩ := boundary path
      exact .inl rfl
    | cons => exact .inr ⟨_,_,_,_,rfl⟩

end Theseus.Library.Concurrent
