import Theseus.Applications.SeekClient.Calls

/-! A probe observes a search result with the automatic objects still
live. A nonzero result returns early. A zero result leaves the same
owned objects available for the second search. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File} {x : Probe}

theorem Probe.admissible (x : Probe) (ok : Conditions f a) :
    Conditions (x.frame f) (x.query a) :=
  ⟨ok.names,ok.length,ok.fits⟩

theorem branch (ok : Conditions f a) (spec : Spec p a.d) (fit : Fits x.guard.answer) :
    held γ ok 0 ⊢ wp p (.live (pending f a (some x)) [] (ready f a)) [] (finish (observation a (some x))) := by
  apply (x.guard.enter (e:=call (x.frame f) (x.query a)) (k:=returnCode f a)).wp
  have first := x.admissible ok
  apply callAt first spec (n:=0) (fun _ _ => rfl) (room first (by decide))
  have paid : 0 + slots (x.query a) ≤ 23 := by
    rw [Nat.zero_add]
    exact Nat.le_trans (Mode.slots_le ..) (small first _)
  have equal : (x.query a).answer = a.answer := rfl
  by_cases zero : a.answer = 0
  · apply (x.guard.continueAt (v:=(x.query a).answer) (by simp [equal,zero])).wp
    rw [show observation a (some x) = a.answer by simp [observation,zero]]
    exact finishCall ok spec paid
  · apply (x.guard.returnAt (returnStmt f a) (v:=(x.query a).answer) (k:=[.endCall "main" .int])
      (by simp [equal,zero]) (Automatic.Site.literal_int _ fit)).wp
    rw [show observation a (some x) = x.guard.answer by simp [observation,zero]]
    exact leave (n:=0 + slots (x.query a)) ok

theorem guarded (entry : Starts p f a (some x)) (ok : Conditions f a)
    (spec : Spec p a.d) (fit : Fits x.guard.answer) :
    VerifiedMain p (· = observation a (some x)) (fun _ => False) :=
  start entry ok (fun _ => branch ok spec fit)

end Theseus.Applications.SeekClient
