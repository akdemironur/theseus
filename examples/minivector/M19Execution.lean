import M16Trace
import M18Wrapper
import M06Bridge

namespace Theseus.Library.Mini.Self
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q v : State} {x : Item}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  {xs : List Int} {b d : Int}

-- Collect observations from the very run quantified over by the caller.
theorem prefix_of_segment {p : Program} {start stop : Theseus.State} {w : List RollbackTrace.Event}
    (h : Segment p start stop w) :
    ∀ ρ, Behavior.Run p start ρ → ∃ n,
      (∀ t < n, Step p .all (ρ t) (ρ (t+1))) ∧ ρ n = stop ∧ App.observed ρ n = w := by
  induction h with
  | refl => exact fun _ run => ⟨0, by simp, run.1, rfl⟩
  | @next k vs m w _ _ obs _ ih =>
    intro ρ run
    have edge := run.2 0
    rw [run.1] at edge
    rcases edge with first | ⟨stuck, _⟩
    · obtain ⟨n, steps, last, trace⟩ :=
        ih _ first (fun j => ρ (j+1)) ⟨rfl, fun j => run.2 (j+1)⟩
      refine ⟨n+1, ?_, last, ?_⟩
      · intro t lt
        cases t with
        | zero => rwa [run.1]
        | succ t => exact steps t (Nat.lt_of_succ_lt_succ lt)
      · rw [App.observed,trace,run.1,obs _ first]
    · rcases progress p (.live k vs m) with ⟨_, hf⟩ | ⟨_, u, hu⟩
      · cases hf
      · exact False.elim (stuck ⟨u, step_sound hu⟩)

def setup (m : Memory) (s : Site) (q : State) (x : Item) :=
  Push.table (inner m s) s x (Push.next q)
def pending (k : Code) := Instr.drop :: Push.tail (tail k)
def growCall (m : Memory) (s : Site) (q : State) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke (Source.info "118:5" .void) growName [0,1,2] :: pending k)
    (.ptr x.loc :: .num (Push.next q) :: .ptr s.loc :: vs) (setup m s q x)

theorem advance (h : Ready m s q) : Ready (inner m s) s q :=
  h.extend (fun _ lt => inner_prior lt) (inner_runtime h.runtime)

theorem outerFrame (h : Ready m s q) (x : Item) :
    Wrapper.Frame (inner m s) (setup m s q x) := Push.frame (advance h)

-- The last argument is the same live object read by at(0).
theorem through_push {stop : Theseus.State} {w : List RollbackTrace.Event}
    (h : Ready m s q) (first : q.Borrow 0 x)
    (hd : gather order stack = ([.loc s.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+4 ≤ 2^31) (full : q.size = q.cap) (le : q.size < limit)
    (run : Segment App.program (growCall m s q x k vs) stop w)
    (step : growCall m s q x k vs ≠ stop) :
    Segment App.program (.live (.invoke i App.symbol order :: k) stack m) stop w := by
  have old := advance h
  have borrow := Tracked.Members.dynamic (old.items _ first.mem)
  have f := outerFrame h x
  have active : Inside (setup m s q x) s q := Push.view old
  obtain ⟨_,root,_⟩ := (borrow.transport (fun _ _ => f.prior _) f.runtime).root
  have look : (setup m s q x).lookup "d17" = .ok (.loc x.loc) := rfl
  let a := Push.localSite (inner m s) s x
  have rt : a.before.constantFloor = none := (old.body (arg := Push.arg x)).runtime
  have sz := inner_size m s
  apply enter h first hd ordinary (by omega)
  intro order' stack' gathered
  refine (Push.prepare (i := pushInfo) rfl old borrow gathered (ordinary_tail ordinary)
    (by omega) (by omega) le).trans ?_
  exact Segment.call3 run step
    (Object.addressOf (active.self _) active.vector.layout.direct.address)
    (Automatic.Site.readInt (s := a) Push.nonzero rt)
    (Object.addressOf (Eval.var look) root.address)

theorem callerFrame {cost : Nat} {writes fresh : Nat → Prop}
    (step : Added (inner m s) out cost writes fresh) :
    App.frame m (close m out) writes fresh := by
  have sz := inner_size m s
  refine ⟨rfl, fun j lt no => (step.same j (by omega) no).trans (inner_prior lt), ?_⟩
  intro j lo hi no
  by_cases old : j < (inner m s).blocks.size
  · exact step.dead j (inner_holes lo old)
  · exact step.holes j (by omega) hi no

theorem kept (h : Ready m s q) (next : Ready out s v) :
    Ready (close m out) s v := next.transport (fun _ _ _ => rfl) h.runtime

theorem charged {c : Budget} (h : Ready m s q) (bill : PlanAt out q.plan c) :
    PlanAt (close m out) q.plan c := bill.transport (fun _ _ _ => rfl) h.runtime

end Theseus.Library.Mini.Self
