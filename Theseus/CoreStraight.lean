import Theseus.CoreCheck

/-! Derived rule for straight-line portions. Every application proves
that the unrestricted successor list is a singleton, which is stronger
than just evaluating the default step. -/
namespace Theseus.CoreLife
open Ledger

structure Straight (p : Program) (x : Point) (w : List Event) (y : Point) : Prop where
  chart : To checks p x y
  path : Walk p .all x.state w y.state
  through : ∀ {v o}, Walk p .all x.state v (.final o) →
    ∃ rest, v = w ++ rest ∧ Walk p .all y.state rest (.final o)

variable {p : Program} {x y z : Point} {w u : List Event}

theorem Straight.refl : Straight p x [] x :=
  ⟨Region.cut rfl,.refl,fun run => ⟨_,rfl,run⟩⟩

theorem Straight.trans (a : Straight p x w y) (b : Straight p y u z) :
    Straight p x (w ++ u) z := by
  refine ⟨a.chart.trans b.chart,a.path.trans b.path,fun run => ?_⟩
  obtain ⟨_,rfl,tail⟩ := a.through run
  obtain ⟨rest,rfl,last⟩ := b.through tail
  exact ⟨rest,(List.append_assoc ..).symm,last⟩

theorem Straight.step (live : ∃ k vs m, x.state = .live k vs m)
    (ok : x.ok checks = true) (only : outgoing p x.state = [y.state])
    (next : x.next checks y.state = some y) :
    Straight p x (observe x.state y.state) y := by
  have edge : Step p .all x.state y.state :=
    mem_outgoing.mp (by rw [only]; exact .head _)
  refine ⟨To.instruction ok only next, .single edge, ?_⟩
  intro v o run
  generalize eq : x.state = s at run
  cases run with
  | refl => obtain ⟨_,_,_,h⟩ := live; cases h.symm.trans eq
  | cons st path =>
    rw [← eq] at st
    have one := mem_outgoing.mpr st
    rw [only] at one
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_,rfl,path⟩

def target (p : Program) (s : State) : State := (outgoing p s).headD s

theorem Straight.front {s : State} {b d : Book}
    (live : (match s with | .live .. => true | _ => false) = true)
    (ok : site b s = true) (present : valid b s = true)
    (only : outgoing p s = [target p s])
    (frame : edit s (target p s) = true)
    (obs : observe s (target p s) = u)
    (next : replay b u = some d)
    (tail : Straight p ⟨target p s,d⟩ w y) :
    Straight p ⟨s,b⟩ (u ++ w) y := by
  have edge : Straight p ⟨s,b⟩ (observe s (target p s)) ⟨target p s,d⟩ :=
    Straight.step (x := ⟨s,b⟩) (y := ⟨target p s,d⟩) (by cases s <;> simp_all) (Bool.and_eq_true_iff.mpr ⟨ok,present⟩) only
      (next_iff.mpr ⟨frame,by change replay b (observe s _) = _; rw [obs]; exact next,rfl⟩)
  rw [← obs]
  exact edge.trans tail

theorem Straight.silent {s : State} {b : Book}
    (live : (match s with | .live .. => true | _ => false) = true)
    (ok : site b s = true) (present : valid b s = true)
    (only : outgoing p s = [target p s])
    (frame : edit s (target p s) = true)
    (obs : observe s (target p s) = [])
    (tail : Straight p ⟨target p s,b⟩ w y) :
    Straight p ⟨s,b⟩ w y :=
  Straight.front (u := []) live ok present only frame obs rfl tail

theorem Straight.closed (a : Straight p x w y) (ok : y.ok checks = true)
    (fin : y.state = .final o) : Closed checks p x :=
  a.chart.thenRegion (Region.stop ok fin)

theorem Straight.exact (a : Straight p x w y) (fin : y.state = .final o) :
    Walk p .all x.state v (.final r) ↔ v = w ∧ r = o := by
  constructor
  · intro run
    obtain ⟨rest,rfl,last⟩ := a.through run
    rw [fin] at last
    cases last with
    | refl => simp
    | cons st _ => cases st
  · rintro ⟨rfl,rfl⟩; rw [← fin]; exact a.path

end Theseus.CoreLife
