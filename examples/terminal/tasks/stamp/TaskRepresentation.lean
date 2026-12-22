import Spec
open App Theseus.Framework.Invoke

theorem Answers.Representation : App.Representation := by
  intro xs j
  simp only [window, List.map_const', List.length_drop, suffix]
