import Spec
open App Theseus.Framework.Buffer.Mutable

theorem Answers.White : App.White := by
  unfold App.White allowed inv
  intros
  mut_unpack
  mut_pure
