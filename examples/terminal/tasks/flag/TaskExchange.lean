import Spec
open Theseus.Framework.Buffer.Mutable

theorem Answers.Exchange : App.Exchange := by
  intro a xs i j perm hi hj
  exact exchange perm hi hj
