import Theseus.Library.Concurrent.Preservation

/-! Global progress allows a worker to wait. A held guard has either a
valid ordinary step or the matching scoped release. With a free guard,
main or the next unjoined worker can always take a transition. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

def Enabled (p : Program) (c : Source O A) (s : Pool O A) :=
  ∃ next, Advance p c (.running s) next

private theorem runnable {k : Round} (join : s.round.Join t k) (active : s.round.stage t = .active)
    (free : s.owner = none) (cur : s.current = .live [] [] m) : Enabled p c s := by
  cases pc : (s.workers t).pc with
  | idle =>
    cases todo : (s.workers t).todo with
    | nil => exact ⟨_,.running (.join join ⟨pc,todo⟩ (by rw [free]; simp))⟩
    | cons => exact ⟨_,.running (.call active pc todo)⟩
  | wait => exact ⟨_,.running (.lock active pc free cur)⟩
  | reply => exact ⟨_,.running (.ret active pc)⟩

theorem Pool.enabled_free (free : s.owner = none) (cur : s.current = .live [] [] m) :
    Enabled p c s := by
  cases stage : s.round with
  | init => exact ⟨_,.running (.start (t := false) (r := .left) (by rw [stage]; exact .left))⟩
  | left => exact ⟨_,.running (.start (t := true) (r := .both) (by rw [stage]; exact .right))⟩
  | both =>
    exact runnable (t := false) (k := .right) (by rw [stage]; exact .left)
      (by rw [stage]; rfl) free cur
  | right =>
    exact runnable (t := true) (k := .done) (by rw [stage]; exact .right)
      (by rw [stage]; rfl) free cur
  | done => exact ⟨_,.joined stage free cur⟩

theorem Loan.enabled {y : X} {v : Value} (held : s.owner = some t)
    (loan : Loan p c.toInterface d x s t op v m a z y) : Enabled p c s := by
  rcases live_segment loan.path with stop | ⟨i,k,vs,out,cur⟩
  · exact ⟨_,.running (.unlock held loan.waiting stop loan.result)⟩
  · obtain ⟨b,step⟩ := live_progress p (i :: k) vs out
    rw [← cur] at step
    exact ⟨_,.running (.instruction held cur step)⟩

theorem Invariant.progress :
    Invariant p c d r γ s ⊢ ⌜(∃ x, Trace c d s.workers s.log x ∧ Joined s) ∧ Enabled p c s⌝ := by
  unfold Invariant Mutex
  cases owner : s.owner with
  | none =>
    simp only [Free]
    iintro ⟨%x,%good,%m,%h,-⟩
    ipureintro
    exact ⟨⟨x,good⟩,Pool.enabled_free owner h.1⟩
  | some t =>
    simp only [Held]
    iintro ⟨%x,%good,%op,%v,%out,%a,%z,%y,%loan,-⟩
    ipureintro
    exact ⟨⟨x,good⟩,loan.enabled owner⟩

theorem Invariant.join (good : Verified p c d r Q) (done : s.round = .done)
    (free : s.owner = none) (cur : s.current = .live [] [] m) :
    Invariant p c d r γ s ⊢ wp p (c.finish m) [] (results (Q s.log) (fun _ => False)) := by
  simp only [Invariant,Mutex,free,Free]
  iintro ⟨%x,%facts,%u,%data,H⟩
  have eq : u = m := (State.live.inj (data.1.symm.trans cur)).2.2
  subst u
  have room := data.2
  unfold Model.room at room
  have complete : ∀ t, (s.workers t).complete := fun t => facts.2 t (by rw [done]; rfl)
  iapply good.post γ s.workers s.log x m facts.1 complete (by omega) $$ H

end Theseus.Library.Concurrent
