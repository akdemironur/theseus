import Theseus.Applications.RemitLink

namespace checks
open Theseus Theseus.Applications Theseus.Framework.Automatic
open Theseus.Applications.Settlement Theseus.Library.Unique Theseus.Library.Bonus

/--
error: unsolved goals
case «examples/library/payment.cpp:9:5»
p : Program
V : View
entry : Entry p (statements payment)
owners : Spec p V
credit : Observation p award.key 5
⊢ 31 + 5 = 35
-/
#guard_msgs in
example {p : Program} {V : View} (entry : Entry p (statements payment))
    (owners : Spec p V) (credit : Observation p award.key 5) : Complete p 35 := by
  cpp_client

example : award.fn ≠ Credit.combined.fn := by
  intro h
  have differs := congrArg Func.body h
  cases differs

end checks
