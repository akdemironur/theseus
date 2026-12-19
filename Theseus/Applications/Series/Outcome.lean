import Theseus.Framework.ResultGuard
import Theseus.Library.Mini.HistoryEntry
import Theseus.Library.Mini.ClientEntry
import Theseus.Applications.Series.Projection
import Theseus.Library.Reverse.ClientArray

/-! The last expression observes capacity. A guarded caller first observes
size and can instead return early. The two paths have different costs but
must both retain the saved pointer and the original sources for cleanup. -/
noncomputable section
namespace Theseus.Applications.Series
open Library Mini Mini.Caller Mini.History Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Probe where
  guard : Framework.ResultGuard
  site : String

def extra : Option Probe → Nat
  | none => 0
  | some _ => 1

def admitted : Option Probe → Prop
  | none => True
  | some q => Fits q.guard.answer

def observed (cap : Int) (size : Nat) : Option Probe → Int
  | none => cap
  | some q => if size = 0 then cap else q.guard.answer

def after (g : File) (pos : String) : Option Probe → List Stmt
  | none => [History.answer g pos]
  | some q => [q.guard.statement (getter g.vector sizeName q.site),History.answer g pos]

def finalCode (g : File) (pos : String) (probe : Option Probe) : Code :=
  (after g pos probe).map Instr.exec ++ [.leave,.endCall "main" .int]

variable {p : Program} {c : Views} {g : File} {a : Input} {d : Owners} {q : Mini.State}
  {m : Memory} {γ : GName} {b : Budget} {ptr : Saved} {w : Word} {Φ : Post}
  {pos : String} {R : Assertion} {probe : Option Probe}

def released (p : Program) (γ : GName) (z : Int) (Φ : Post) :=
  ∀ out word, out.scopes = [{}] → EmptyScope.reclaimed out →
    iprop(heap γ out ⊢ wp p (.live ending [.num z] out) word Φ)

theorem report (spec : Caller.Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (legal : b.Legal)
    (room : m.blocks.size + 2*q.size + 5 ≤ 2^31) (last : released p γ q.cap Φ) :
    heap γ m ∗ c.loan γ d q b ∗ d.sources c γ q.plan ∗ ptr.rights γ ⊢
      wp p (.live (finalCode g pos none) [] m) w Φ := by
  refine To.wp (t := .live (.eval (getter g.vector capacityName pos) :: returning) [] m)
    (Segment.one rfl rfl) ?_
  apply Observation.capacity (k := returning) spec (h.names ok).1 (.refl _ _) h.valid h.plan
    (fun _ _ => rfl) (by omega)
  intro out live _ step
  have size := step.size
  refine To.wp (t := .live (.leave :: ending) [.num q.cap] out) (Segment.one rfl rfl) ?_
  exact Caller.close spec (h.observed step live) legal (by omega) last

theorem finalObservation (spec : Caller.Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (legal : b.Legal)
    (room : m.blocks.size + 2*q.size + 5 + extra probe ≤ 2^31)
    (fits : admitted probe) (last : released p γ (observed q.cap q.size probe) Φ) :
    heap γ m ∗ c.loan γ d q b ∗ d.sources c γ q.plan ∗ ptr.rights γ ⊢
      wp p (.live (finalCode g pos probe) [] m) w Φ := by
  cases probe with
  | none => exact report spec ok h legal room last
  | some test =>
    have budget : m.blocks.size + 2*q.size + 5 + 1 ≤ 2^31 := room
    let expr := getter g.vector sizeName test.site
    apply (test.guard.enter (e:=expr) (k:=finalCode g pos none)).wp
    apply Observation.size (k := test.guard.after (finalCode g pos none)) spec
      (h.names ok).1 (.refl _ _) h.valid h.plan (fun _ _ => rfl) (by omega)
    intro out live _ step
    have size := step.size
    have current := h.observed step live
    by_cases empty : q.size = 0
    · apply (test.guard.continueAt (v:=q.size) (by omega)).wp
      rw [show observed q.cap q.size (some test) = q.cap by simp [observed,empty]] at last
      exact report spec ok current legal (by omega) last
    · apply (test.guard.returnAt (History.answer g pos) (k:=[.endCall "main" .int])
        (v:=q.size) (by omega) (Automatic.Site.literal_int _ fits)).wp
      rw [show observed q.cap q.size (some test) = test.guard.answer by simp [observed,empty]] at last
      exact Caller.close spec current legal (by omega) last

end Theseus.Applications.Series
