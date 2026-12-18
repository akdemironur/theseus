import Theseus.CoreSafety
import Lean.Elab.Tactic.Decide

/-! Proof production on ordinary programs. The front end for the
verification conditions reduces a basic block and leaves an obligation
per outgoing arc at a branch. It can also check a symbolic region with
an open exit. Neither the checker nor its soundness argument takes a
trace, a step bound, a proposed outcome or an arity cutoff. -/
namespace Theseus.CoreLife
namespace Validator

variable {p : Program} {x : Point} {Q : Point → Prop}

/-- Local transfer at an instruction, retaining *all* alternatives.
Failure of a single edit rejects the instruction. -/
def infer (p : Program) (x : Point) : Option (List Point) := do
  guard (x.ok checks)
  (outgoing p x.state).mapM (x.next checks)

private theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) {a : α} (mem : a ∈ xs) :
    ∃ b ∈ ys, f a = some b := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons u us ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs,tail,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨v,.head _,head⟩
    obtain ⟨b,m,eq⟩ := ih tail later
    exact ⟨b,.tail _ m,eq⟩

theorem infer_sound {ys : List Point} (h : infer p x = some ys)
    (rest : ∀ y ∈ ys, Region checks p y Q) : Region checks p x Q := by
  unfold infer at h
  simp only [guard] at h
  split at h <;> try contradiction
  refine Region.fork (by assumption) fun t ht => ?_
  obtain ⟨y,mem,next⟩ := mapped (f := x.next checks) h ht
  exact ⟨_,next,rest y mem⟩

def successorsAt (p : Program) (x : Point) := (infer p x).getD []

theorem finish (pass : infer p x = some []) : Region checks p x Q :=
  infer_sound pass (by simp)

def next (p : Program) (x : Point) := (successorsAt p x).headD x

theorem straight (one : infer p x = some [next p x])
    (tail : Region checks p (next p x) Q) :
    Region checks p x Q :=
  infer_sound one (fun _ mem => (List.mem_singleton.mp mem).symm ▸ tail)

def Arms (p : Program) (Q : Point → Prop) (xs : List Point) :=
  ∀ y ∈ xs, Region checks p y Q

theorem fork (h : (infer p x).isSome = true)
    (arms : Arms p Q (successorsAt p x)) : Region checks p x Q := by
  refine infer_sound (ys := successorsAt p x) ?_ arms
  unfold successorsAt
  cases eq : infer p x <;> simp_all

theorem split {ys : List Point} (more : ys.isEmpty = false)
    (head : Region checks p (ys.headD (start p)) Q) (tail : Arms p Q ys.tail) :
    Arms p Q ys := by
  cases ys with
  | nil => contradiction
  | cons a xs =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact head
    · exact tail b later

theorem ended {ys : List Point} (last : ys.isEmpty = true) : Arms p Q ys := by
  simp [Arms,List.isEmpty_iff.mp last]

/- Guard the tactic's reduction before requesting a kernel-checked
reflexivity theorem. This also works on open terms under binders. -/
open Lean Meta Elab Tactic in
scoped elab "lifetime_eq" : tactic =>
  closeMainGoalUsing `lifetime_eq fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_,lhs,rhs) := goal.eq? | throwError "expected a local equality"
    unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs do
      throwError "the local obligation did not reduce"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

/- The block tactic stops on a fork. No recursive traversal of
the arms is performed. At a symbolic cut use To.thenRegion to supply
a separately derived lemma. -/
scoped macro "lifetime_block" : tactic =>
  `(tactic| repeat first
    | (refine Region.cut ?_; lifetime_eq)
    | (refine finish ?_; lifetime_eq)
    | (refine straight ?_ ?_; lifetime_eq))

scoped macro "lifetime_fork" : tactic =>
  `(tactic| (refine fork ?_ ?_
             · lifetime_eq
             repeat' first
               | (refine ended ?_; lifetime_eq)
               | (refine Validator.split ?_ ?_ ?_; lifetime_eq)))

scoped macro "validate_lifetime" : tactic =>
  `(tactic| (refine Accepted.mk ?_ ?_
             · lifetime_eq
             lifetime_block))

end Validator
end Theseus.CoreLife
