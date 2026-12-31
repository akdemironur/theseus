import Spec

theorem Answers.Exchange : App.Exchange := by
  intro ys i j hi hj
  simpa [App.swap, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    using List.set_set_perm hi hj
