import Theseus.Library.Recovery.Child
import Theseus.Library.Recovery.Body
import Theseus.RunTrace

/-! Fixed interpreter witnesses are separate from the universal proofs. -/
namespace Composition.Reachable
open Theseus RollbackTrace Library.Recovery

def reset : Ticket := ⟨⟨3,0⟩,0,"_ZN5ResetD1Ev"⟩
def outer : Ticket := ⟨⟨3,0⟩,0,"_ZN5OuterD1Ev"⟩
def inner : Ticket := ⟨⟨4,0⟩,0,"_ZN5InnerD1Ev"⟩

def childEvents : List Event := [.adopted reset,.entered reset]
def bodyEvents : List Event := [.adopted outer,.adopted inner,.entered inner,.entered outer]

private def normal : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem witness {p : Program} {w : List Event} {n : Int}
    (done : normal (record p 256 (initial p)) = some (w,n)) :
    Walk p .all (initial p) w (.final (.normal n)) := by
  apply record_sound (fuel := 256)
  generalize record p 256 (initial p) = run at *
  match run with
  | some (ev,.normal x) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

theorem childRun : Walk child .all (initial child) childEvents (.final (.normal 42)) :=
  witness (by decide +kernel)

theorem bodyRun : Walk body .all (initial body) bodyEvents (.final (.normal 24)) :=
  witness (by decide +kernel)

#print axioms childRun
#print axioms bodyRun

end Composition.Reachable
