import Spec
open App Theseus.Framework.Invoke

theorem Answers.Store : App.Representation → App.Store := by
  intro repr xs j bound
  rw [repr, repr]
  exact (suffix 6).step xs j bound
