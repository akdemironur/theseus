import Theseus.Library.Unique.First

/-! Independent clients of the move-only owner's public interface. -/
namespace Theseus.Library.Unique.Client
open Caller

def firstFile := source "examples/library/unique_a.cpp"

theorem first_owner {p : Program} {V : View}
    (entry : EntryA p firstFile 42) (spec : Spec p V) :
    Complete p 42 :=
  first spec entry (by decide) (by unfold Logic.Fits; decide)

theorem callerA {p : Program} {V : View}
    (entry : EntryA p firstFile 42) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 42) (fun _ => False) :=
  (first_owner entry spec).verified

end Theseus.Library.Unique.Client
