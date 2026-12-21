import Theseus.Framework.VCMode
import Theseus.Framework.RangeClientMode

/-! Optional list model for a natural countdown. The four pure laws
contain no program, memory, continuation, VC, proof tactic or result
witness. An actual source update must compute the specified point. -/
namespace Theseus.Framework.Invoke

structure Countdown where
  image : List Int → Nat → List Int
  point : List Int → Nat → Int
  result : List Int → List Int
  start : ∀ xs, image xs xs.length = xs
  width : ∀ xs n, (image xs n).length = xs.length
  step : ∀ xs j, j+1 ≤ xs.length → (image xs (j+1)).set j (point xs j) = image xs j
  finish : ∀ xs, image xs 0 = result xs

def Countdown.loop (a : Countdown) (xs : List Int) : Buffer.Loop Nat where
  valid j := j ≤ xs.length
  slots _ := 2
  locals j := [j]
  data := a.image xs
  rank j := j

/-- Pure suffix invariant for a constant write, with arbitrary signed value. -/
def suffix (v : Int) : Countdown where
  image xs j := xs.take j ++ List.replicate (xs.length-j) v
  point _ _ := v
  result xs := List.replicate xs.length v
  start := by intro; simp
  width := by intro; intro; simp; omega
  step := by
    intro xs j bound
    have len : (xs.take j).length = j := by simp; omega
    rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc,
      List.set_append_right _ _ (by omega),len,Nat.sub_self,
      show xs.length-j = xs.length-(j+1)+1 by omega,List.replicate_succ]
    rfl
  finish := by intro; simp

/-- Recover the library preceding the executable entry for a translation
unit with an inline provider. The command still requires Header.Linked. -/
def beforeMain (p : Program) : Program :=
  {p with funcs := p.funcs.takeWhile (·.name != "main")}

macro "cpp_countdown " d:term:arg " using " a:term:arg : tactic =>
  `(tactic| (
    apply Buffer.implement $d (by rfl) (by rfl) (by rfl)
      (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
    case' base => try (intros; cpp_range_pure)
    intro input xs size domain room
    cpp_vc_run
    cpp_vc_loop (cpp_select% (Definition.position $d 0)) using
      (Countdown.loop $a xs) xs.length
    cpp_vc_auto
    · exact (Countdown.start $a xs).symm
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
      exact Countdown.step $a xs j bound
    · intro j _ stop
      change j = 0 at stop
      subst j
      cpp_vc_run
      exact ⟨⟨_,rfl⟩,rfl,Countdown.finish $a xs⟩))

end Theseus.Framework.Invoke
