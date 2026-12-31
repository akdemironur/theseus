import Spec

theorem Answers.Preserve : App.Exchange → App.Preserve := by
  intro exchange xs ys i j valid perm hi hj
  have kept := (exchange ys i j hi hj).trans perm
  exact ⟨kept, kept.length_eq ▸ valid.1, fun x mem => valid.2 x (kept.mem_iff.mp mem)⟩
