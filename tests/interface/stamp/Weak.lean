import Spec
open App Theseus Framework Framework.Buffer Framework.Buffer.Caller Logic

def Window (a b c : Int) :=
  Fits (11+a) ∧ Fits (11+a+b) ∧ a + b + c = 18

def Weak (p : Program) :=
  ∃ a b c, Window a b c ∧
    Contract p key (· = [4,9,1]) (fun _ => 2) (fun _ => [a,b,c])

theorem client {p : Program} (entry : initial p = initial program) (api : Weak p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  obtain ⟨a,b,c,⟨h1,h2,s⟩,spec⟩ := api
  apply Caller.verify entry
  apply Main.array
  case' continueWith =>
    apply ClientPlan.call (x := 1) (y := 3) spec
    case' rest =>
      apply ClientPlan.finish (x := 11+a+b+c+13)
      case' post => omega
      apply Observe.binary (x := 11+a+b+c) (y := 13)
      case' left =>
        apply Observe.binary (x := 11+a+b) (y := c)
        case' left =>
          apply Observe.binary (x := 11+a) (y := b)
          case' left => apply Observe.binary (x := 11) (y := a)
  all_goals repeat' cpp_buffer_step
  all_goals apply arithmetic_int; unfold Fits at *; omega

theorem forget {p : Program} (api : API p) : Weak p := by
  refine ⟨6,6,6,by unfold Window Fits; omega,?_⟩
  intro γ m base g xs i arg len hArg hLen hRange domain slots
  change xs = [4,9,1] at domain
  subst xs
  exact api.stamp γ m base g [4,9,1] i arg len hArg hLen hRange nonempty slots

-- The arithmetic side conditions are exact, including intermediate overflow.
theorem arithmetic_scope (a b c : Int) :
    Window a b c ↔ Fits (11+a) ∧ Fits (11+a+b) ∧ Fits (11+a+b+c) ∧
      Fits (11+a+b+c+13) ∧ 11+a+b+c+13 = 42 := by
  unfold Window Fits
  omega

example : (2147483647 : Int) + (-2147483629) + 0 = 18 ∧
    ¬ Window 2147483647 (-2147483629) 0 := by unfold Window Fits; omega

-- The sum client cannot distinguish these postconditions, a first-cell
-- observer can. Neither claims the actual provider produces [5,6,7].
example : Window 6 6 6 ∧ Window 5 6 7 ∧
    ¬ (∀ a b c, Window a b c → a = 6) := by
  refine ⟨?_,?_,fun h => ?_⟩
  · unfold Window Fits; omega
  · unfold Window Fits; omega
  · have := h 5 6 7 (by unfold Window Fits; omega)
    omega

#print axioms client
#print axioms arithmetic_scope
