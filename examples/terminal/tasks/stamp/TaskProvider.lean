import Spec

open App Theseus Framework Framework.Buffer Framework.Invoke

def selected := cpp_select% (definition library key)

theorem Answers.Provider : App.Representation → App.Store → App.Provider := by
  intro repr update p link
  let model : Countdown := {
    image := window
    point := fun _ _ => 6
    result := stamped
    start := fun xs => (repr xs _).trans ((suffix 6).start xs)
    width := fun xs j => by rw [repr]; exact (suffix 6).width xs j
    step := update
    finish := fun xs => (repr xs _).trans ((suffix 6).finish xs) }
  constructor
  apply Buffer.implement (selected.link link) (by rfl) (by rfl) (by rfl)
    (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
  case' base => try (intros; cpp_range_pure)
  intro input xs size domain room
  unfold App.allowed at domain
  cpp_vc_run
  cpp_vc_loop (cpp_select% (Definition.position (selected.link link) 0))
    using (model.loop xs) xs.length
  cpp_vc_auto
  · exact (model.start xs).symm
  · intro j bound
    simp only [Countdown.loop] at *
    cpp_vc_run
  · rintro (_|j) bound active
    · exact absurd active (Nat.lt_irrefl _)
    simp only [Countdown.loop] at *
    cpp_vc_run
    all_goals try solve | rw [Countdown.width]; omega
    cpp_vc_next j
    cpp_vc_auto
    cpp_goal "next.footprint"
    fail_if_success (cpp_replay "next.footprint" => exact (suffix 7).step xs j bound)
    cpp_replay "next.footprint" => exact update xs j bound
  · intro j _ stop
    change j = 0 at stop
    subst j
    cpp_vc_run
    exact ⟨⟨_,rfl⟩,rfl,model.finish xs⟩
