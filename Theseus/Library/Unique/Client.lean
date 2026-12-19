import Theseus.Library.Unique.First
import Theseus.Library.Unique.Second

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

def secondFile := source "examples/library/unique_b.cpp"

theorem second_owner {p : Program} {V : View}
    (entry : EntryB p secondFile 10 20 22) (spec : Spec p V) :
    Complete p 20 :=
  second spec entry (by decide) (by decide) (by decide)
    (by unfold Logic.Fits; decide) (by unfold Logic.Fits; decide) (by unfold Logic.Fits; decide)

theorem callerB {p : Program} {V : View}
    (entry : EntryB p secondFile 10 20 22) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 20) (fun _ => False) :=
  (second_owner entry spec).verified

end Theseus.Library.Unique.Client
