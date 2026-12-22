import Theseus.Framework.ScalarCall
import Theseus.Run

/-! A fixed execution is evidence against an incompatible all-orders result.
Keep this client separate from proof search. Every positive claim still needs
its universal proof and every concrete trace needs a successful replay. -/
namespace Theseus.Framework.Playback
open Logic Buffer.Scalar

variable {p : Program} {s t : State} {o v : Outcome} {w : Word}

/-- A complete trace cannot end differently from an all-path segment. -/
theorem agrees (path : Reaches p .all s t) (proof : Segment p s (.final o) w)
    (done : Final t v) : v = o := by
  induction path generalizing w with
  | refl => cases done; cases proof; rfl
  | cons step _ ih =>
    cases proof with
    | refl => cases step
    | next _ branches => exact ih (branches _ step) done

theorem returns {m : Memory} {z : Int} (trace : Reaches p .all s (.final o))
    (proof : To p s (.live [] [.num z] m)) : o = .normal z :=
  agrees trace (proof.trans (Segment.one rfl rfl)) .done

theorem replay {fuel : Nat} (h : run p fuel s = some o) : Reaches p .all s (.final o) := by
  obtain ⟨_,path,done⟩ := run_sound (mode := .all) h
  cases done
  exact path

/-- Use `decide +kernel` on this projection. A timeout, fault or termination
without an ordinary result cannot supply a numeric witness. -/
def normal (p : Program) (s : State) (fuel : Nat) : Option Int :=
  match run p fuel s with
  | some (.normal n) => some n
  | _ => none

theorem witness {n : Int} (fuel : Nat) (h : normal p s fuel = some n) :
    Reaches p .all s (.final (.normal n)) := by
  apply replay (fuel := fuel)
  unfold normal at h
  split at h
  · rename_i _ eq
    cases h
    exact eq
  · contradiction

/-- A one-element slice in an ordinary runtime memory. Clients still have
to justify representability and every additional domain assumption. -/
def singleton (x : Int) : View :=
  let b : Block := { storage := .auto, ty := some .int, size := 1, fill := .num x, cells := ∅ }
  { caller := { blocks := #[none, some b] }
    base := ⟨1,0⟩
    xs := [x]
    runtime := rfl
    within := Nat.lt_succ_self _
    live := by
      intro j y h
      cases j with
      | zero =>
        cases h
        exact ⟨b,0,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,rfl⟩
      | succ j => simp at h }

def site : Info := ⟨.int,.prvalue,"playback"⟩

/-- Argument evaluation is complete. The stack holds its reversed values. -/
def start (key : String) (view : View) (arg : Int) : State :=
  .live [.invoke site key [0,1,2]]
    [.num arg,.num view.xs.length,.ptr view.base] view.caller

end Theseus.Framework.Playback
