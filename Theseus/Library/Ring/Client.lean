import Theseus.Library.Ring.ClientRules
import Theseus.Library.Ring.WindowProof
import Theseus.Library.Ring.WeightedProof

/-! Open uses of the paired operations. The same interface handles
non-full, capacity-one and longer full windows. -/
namespace Theseus.Library.Ring.Client

/-- Both hand clients consume the same interface. Recover allows the
caller to end unrelated lifetimes while retaining the borrow. -/
structure Provided (p : Program) (V : View) (A : Attachment) (I : IteratorView)
    (L : IteratorLifetime I) : Prop where
  operations : API p V A I L
  recover : Recover V A

theorem callerWindow {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String} (entry : Entry p file 3 (Window.tail file))
    (library : Provided p V A I L) : Logic.VerifiedMain p (· = 20) (fun _ => False) :=
  verifyWindow library.operations library.recover entry

theorem callerWeighted {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String} (entry : Entry p file 4 (Weighted.tail file))
    (method : isMethod p unequalName = true)
    (library : Provided p V A I L) : Logic.VerifiedMain p (· = 50) (fun _ => False) :=
  verifyWeighted library.operations library.recover method entry

variable {p : Program} {V : View} (api : Operations p V)
include api

theorem roundtrip (x : Int) (n : Nat) (pos : 0 < n) :
    Exchange p V n [] x x [] 23 := by
  apply exchange api
  · simp [Model.window,Nat.sub_eq_zero_of_le pos]
  · simp [pushCost,Ne.symm (Nat.ne_of_gt pos)]

theorem overwrite_one (old x : Int) :
    Exchange p V 1 [old] x x [] 30 := by
  apply exchange api <;> rfl

theorem overwrite (first second x : Int) (xs : List Int) :
    Exchange p V (xs.length + 2) (first :: second :: xs) x second (xs ++ [x]) 30 := by
  apply exchange api
  · simp [Model.window]
  · simp [pushCost]

end Theseus.Library.Ring.Client
