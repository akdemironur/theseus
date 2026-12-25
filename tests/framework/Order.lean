import Theseus.Explore
import Theseus.Framework.Order
import OrderPost
import OrderSet

namespace checks
open Theseus Theseus.Logic Theseus.Framework.Order

theorem decimal (x y : Int) (scale : Fits (x*10)) (sum : Fits (x*10+y)) :
    Calculate orderpost (byValue "pair") x y (x*10+y) := by
  cpp_order

theorem octal (x y : Int) (scale : Fits (y*8)) (sum : Fits (x+y*8)) :
    Calculate orderset (byValue "combine") x y (x+y*8) := by
  cpp_order

theorem post_checked : VerifiedMain orderpost (fun n => n = 3 ∨ n = 12) (fun _ => False) := by
  cpp_order

theorem set_checked : VerifiedMain orderset (fun n => n = 172 ∨ n = 139) (fun _ => False) := by
  cpp_order

/- Existential evidence only. Each membership certificate is independent
of the universal derivation. No test needs exhaustive reduction in Lean. -/
deriving instance DecidableEq for Outcome
set_option maxRecDepth 8192

theorem post_lr : OutcomeOf orderpost (.normal 3) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)

theorem post_rl : OutcomeOf orderpost (.normal 12) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)

theorem set_lr : OutcomeOf orderset (.normal 172) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)

theorem set_rl : OutcomeOf orderset (.normal 139) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)

theorem post_reject : ¬ VerifiedMain orderpost (· = 3) (fun _ => False) := by
  intro wrong
  cases wrong.only post_rl

theorem set_reject : ¬ VerifiedMain orderset (· = 139) (fun _ => False) := by
  intro wrong
  cases wrong.only set_lr

end checks
