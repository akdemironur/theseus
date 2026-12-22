import Spec
open App Theseus.Framework.Buffer.Mutable

theorem Answers.Red : App.Exchange → App.Red := by
  intro law
  unfold App.Red allowed inv
  intro xs a lo mid hi
  intros
  mut_unpack
  constructor
  · apply law <;> first | assumption | omega
  · unfold App.swap
    mut_pure
