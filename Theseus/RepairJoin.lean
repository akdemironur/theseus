import Theseus.RepairJoinPath
import Theseus.RepairChoice

/-! An open chart to a common join. Check only the local arms of each
fork. The certificate of the suffix occurs once, outside the choice.
Distinct handler observations witness the different schedules. -/
namespace Theseus.CoreLife
open Ledger

/-- A silent fork whose arms agree at an interface and have a common
ledger projection. Only the projection agrees. The machines may diverge
inside the arms. No restriction on the number of alternatives. -/
theorem Straight.join {p : Program} {x y : Point} {w : List Event}
    (live : ∃ k vs m, x.state = .live k vs m)
    (ok : x.ok checks = true) (someEdge : (outgoing p x.state).isEmpty = false)
    (arms : ∀ t ∈ outgoing p x.state, ∃ a, x.next checks t = some a ∧
      observe x.state t = [] ∧ Straight p a w y) :
    Straight p x w y := by
  refine ⟨Region.fork ok ?_,?_,?_⟩
  · intro t mem
    obtain ⟨a,e,_,s⟩ := arms t mem
    exact ⟨a,e,s.chart⟩
  · obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp someEdge)
    obtain ⟨a,e,silent,s⟩ := arms t mem
    have h := s.path
    rw [(next_iff.mp e).2.2] at h
    simpa only [silent,List.nil_append] using Walk.cons (mem_outgoing.mp mem) h
  · intro v o path
    generalize eq : x.state = s at path
    cases path with
    | refl => obtain ⟨_,_,_,h⟩ := live; cases h.symm.trans eq
    | cons st path =>
      subst s
      obtain ⟨a,e,silent,s⟩ := arms _ (mem_outgoing.mpr st)
      rw [silent,List.nil_append]
      rw [← (next_iff.mp e).2.2] at path
      exact s.through path

namespace Repair.Join
open Choice
open scoped Theseus.CoreLife.Repair

theorem permitted_order (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) (first : Bool) :
    Step (withHandler body) .all (splitPoint g b tail).state (order g b tail first).state ↔
      b = false ∨ first = true := by
  rw [← mem_outgoing,orders]
  cases b <;> cases first <;> simp [order,ctorCode,inc,arg]

theorem one (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) :
    Straight (withHandler body) (enter g (.seq [retry b,tail]))
      [.reserved address (g+1),.retired address (g+1)] (enter (g+1) tail) := by
  refine (begin_attempt body g b tail).trans (u := [.retired address (g+1)]) ?_
  refine Straight.join ⟨_,_,_,rfl⟩
    (Bool.and_eq_true_iff.mpr ⟨by local_eq, atRoot (by local_eq)⟩) ?_ ?_
  · rw [orders]; rfl
  intro t mem
  rw [orders] at mem
  obtain ⟨first,rfl⟩ : ∃ first, t = (order (g+1) b tail first).state := by
    rcases List.mem_cons.mp mem with eq | other
    · exact ⟨true,eq⟩
    cases b
    · exact ⟨false,List.mem_singleton.mp other⟩
    · contradiction
  exact ⟨order (g+1) b tail first, by local_eq, rfl,
    (failed_arg body g b tail first).trans (restore body (g+1) tail first)⟩

theorem joins (body : Stmt) (g : Nat) (bs : List Bool) :
    Straight (withHandler body) (enter g (chain bs)) (failedEvents g bs)
      (enter (g+bs.length) choose) := by
  induction bs generalizing g with
  | nil => exact .refl
  | cons b bs ih =>
    rw [List.length_cons,show g + (bs.length + 1) = g+1 + bs.length by omega]
    exact (one body g b (chain bs)).trans (ih (g+1))

theorem toFork (xs : List Bool) :
    Straight (exampleProgram xs) (start (exampleProgram xs)) (Choice.shared xs)
      (fork (xs.length+1)) := by
  have h := joins (chain xs) 0 xs
  rw [Nat.zero_add] at h
  exact (setup_handler _).trans (h.trans (last_attempt _ _))

theorem accepted (xs : List Bool) : Accepted (exampleProgram xs) :=
  ⟨screen_handler _ (flow_chain _ _), (toFork xs).chart.thenRegion (closed_fork _ _)⟩

theorem exact (xs : List Bool) (w : List Event) (o : Outcome) :
    Walk (exampleProgram xs) .all (initial (exampleProgram xs)) w (.final o) ↔
      ∃ b, w = trace xs b ∧ o = result b := by
  constructor
  · intro path
    obtain ⟨v,rfl,suffix⟩ := (toFork xs).through path
    obtain ⟨b,h⟩ := fork_cases_handler _ _ suffix
    obtain ⟨rfl,rfl⟩ := ((branch_handler (chain xs) xs.length b).exact (finished _ _)).mp h
    exact ⟨b,rfl,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    have tail := (branch_handler (chain xs) xs.length b).path
    rw [finished] at tail
    exact (toFork xs).path.trans (.cons (fork_edge_handler _ _ b) tail)

/-- Ordered checkpoints on one execution. Each value is loaded from the
actual store at a handler, immediately before it resets the local. -/
inductive Samples (p : Program) : Nat → State → List Int → State → Prop where
  | nil : Reaches p .all s t → Samples p g s [] t
  | next {m : Memory} {ex : ExceptionObject} :
      Reaches p .all s (.live (.exec reset :: .leave :: .endCatch ex :: k) [] m) →
      m.blocks[address.block]? = some (some (object (g+1) .ended)) →
      (m.lookup "i" >>= m.load) = .ok (.num n) →
      Reaches p .all (.live (.exec reset :: .leave :: .endCatch ex :: k) [] m) u →
      Samples p (g+1) u ns t → Samples p g s (n :: ns) t

theorem Samples.reaches (h : Samples p g s ns t) : Reaches p .all s t := by
  induction h with
  | nil path => exact path
  | next before _ _ after _ ih => exact before.trans (after.trans ih)

def values (pick : Nat → Bool) (g : Nat) : List Bool → List Int
  | [] => []
  | b :: bs => (if b || pick g then 1 else 0) :: values pick (g+1) bs

private theorem collect (body : Stmt) (pick : Nat → Bool) (g : Nat) (bs : List Bool)
    {s t : State} (pre : Reaches (withHandler body) .all s (enter g (chain bs)).state)
    (post : Reaches (withHandler body) .all (enter (g+bs.length) choose).state t) :
    Samples (withHandler body) g s (values pick g bs) t := by
  induction bs generalizing s g with
  | nil => exact .nil (pre.trans post)
  | cons b bs ih =>
    let first := b || pick g
    have allowed : b = false ∨ first = true := by cases b <;> simp [first]
    have select := (permitted_order body (g+1) b (chain bs) first).mpr allowed
    have hit := (pre.trans (begin_attempt body g b (chain bs)).path.reaches).trans
      (.cons select (failed_arg body g b (chain bs) first).path.reaches)
    rw [List.length_cons,show g + (bs.length + 1) = g+1 + bs.length by omega] at post
    refine Samples.next hit rfl ?_ (restore body (g+1) (chain bs) first).path.reaches
      (ih _ .refl post)
    change ((catchHeap (g+1) first).lookup "i" >>= Memory.load (catchHeap (g+1) first)) =
      .ok (.num (if first then 1 else 0))
    cases first <;> local_eq

/-- Every independent selection of the parenthesized orders is realizable
together with either last outcome. A braced attempt always observes 1. -/
theorem schedules (xs : List Bool) (pick : Nat → Bool) (last : Bool) :
    Samples (exampleProgram xs) 0 (initial (exampleProgram xs)) (values pick 0 xs)
      (.final (result last)) := by
  refine collect (chain xs) pick 0 xs (setup_handler _).path.reaches ?_
  rw [Nat.zero_add]
  have tail := (branch_handler (chain xs) xs.length last).path
  rw [finished] at tail
  exact (last_attempt _ _).path.reaches.trans
    (.cons (fork_edge_handler _ _ last) tail.reaches)

theorem repeated_choices (xs : List Bool) :
    Accepted (exampleProgram xs) ∧
    (∀ {w s}, Walk (exampleProgram xs) .all (initial (exampleProgram xs)) w s →
      SafeCut (exampleProgram xs) w s) ∧
    (∀ pick last, Samples (exampleProgram xs) 0 (initial (exampleProgram xs))
      (values pick 0 xs) (.final (result last))) ∧
    (∀ w o, Walk (exampleProgram xs) .all (initial (exampleProgram xs)) w (.final o) ↔
      ∃ b, w = trace xs b ∧ o = result b) :=
  ⟨accepted xs,(accepted xs).safety,schedules xs,exact xs⟩

end Repair.Join
end Theseus.CoreLife
