import Spec
open App Theseus.Framework.Buffer.Mutable

theorem Answers.Blue : App.Exchange → App.Blue := by
  intro law
  unfold App.Blue allowed inv
  intro xs a lo mid hi
  intros
  mut_unpack
  constructor
  · apply law <;> first | assumption | omega
  · unfold App.swap
    mut_pure
