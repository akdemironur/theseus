import Theseus.Framework.DiscoverFailure
import Strength

/-! Bounded elimination and independent universal checks on the affine
projection of a selected C++ loop. The imported proof has no dependency
on these trials. The unused second coordinate is a scalar placeholder. -/
namespace DiscoveryControls
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Discovery Discovery.Linear

def source := Flow.discover (Definition.fn Strength.Affine.selected)
def space : Space := (Space.ofPlan (source.toOption.getD default)).classify

open Failure

def domain : List Form := [⟨[1,0,0,0],-715827882⟩]
def target : Form := ⟨[3,0,0,-1],0⟩
def upper : Form := ⟨[-1,0,1,0],0⟩
def balance : Form := ⟨[0,0,-3,1],0⟩
def stronger := [upper,balance,balance.mul (-1)]
def edge := (space.edges.toOption.getD []).headD default
def stopped := (space.regions space.plan.guard false).headD []

theorem origin : source = .ok space.plan := rfl
theorem allBranches : space.edges = .ok [edge] := rfl
theorem allExits : space.regions space.plan.guard false = [stopped] := rfl

def positive : Form := ⟨[0,0,-1,0],1⟩
def partialBound : Form := ⟨[0,0,-2,1],0⟩
def beginBad := entry space domain positive
def exitBad := Failure.finish space domain [upper,balance] stopped target

def pool := positive :: partialBound :: stronger
def afterFirst := round space domain [edge] 2 pool
def stepBad := Failure.step space domain afterFirst edge partialBound
def survivors := prune space domain [edge] 2 pool.length pool

theorem firstRound : afterFirst = partialBound :: stronger := rfl
theorem fixed : survivors = stronger := rfl

theorem beginFails : Violates beginBad [0,0,0,0] :=
  search_sound (n := 1) (by decide)
theorem stepFails : Violates stepBad [1,0,0,0] :=
  search_sound (n := 2) (by decide)
theorem exitFails : Violates exitBad [1,0,1,0] :=
  search_sound (n := 51) (by decide)

theorem refutations : ¬ Valid beginBad ∧ ¬ Valid stepBad ∧ ¬ Valid exitBad :=
  ⟨refute beginFails,refute stepFails,refute exitFails⟩

theorem budget : diagnose exitBad 50 = .exhausted ∧
    diagnose exitBad 51 = .found [1,0,1,0] := ⟨by decide,by decide⟩

private theorem fields {v w : List Int} {a b c d : Form}
    (h : List.Forall₂ (Image v) [some a,some b,some c,some d] w) :
    w = [eval v a,eval v b,eval v c,eval v d] := by
  cases h with | cons x h =>
  cases h with | cons y h =>
  cases h with | cons z h =>
  cases h with | cons t h =>
  cases h
  simp only [Image, Option.some.injEq] at x y z t
  obtain ⟨_,rfl,_,rfl⟩ := x
  obtain ⟨_,rfl,_,rfl⟩ := y
  obtain ⟨_,rfl,_,rfl⟩ := z
  obtain ⟨_,rfl,_,rfl⟩ := t
  rfl

private theorem four {v : List Int} (h : v.length = 4) :
    ∃ n k i t, v = [n,k,i,t] := by
  rcases v with _|⟨n,_|⟨k,_|⟨i,_|⟨t,_|_⟩⟩⟩⟩ <;> simp_all

private def len := Form.mk [1,0,0,0] 0
private def arg := Form.mk [0,1,0,0] 0
private def zero := Form.mk [0,0,0,0] 0
private def inc := Form.mk [0,0,1,0] 1
private def add := Form.mk [0,0,0,1] 3

private theorem arithmetic {v : List Int} (h : ∀ f ∈ stronger, Models v f) :
    eval v upper ≤ 0 ∧ eval v balance ≤ 0 ∧ eval v (balance.mul (-1)) ≤ 0 :=
  ⟨(h upper (by simp [stronger])).2,(h balance (by simp [stronger])).2,
    (h _ (by simp [stronger] : balance.mul (-1) ∈ stronger)).2⟩

theorem inductiveBasis : InductiveRows space domain [edge] stronger := by
  intro f hf
  constructor
  · intro v w h
    obtain ⟨n,k,i,t,rfl⟩ := four h.1
    have lo := (h.2.1 (len.mul (-1)) (by exact List.mem_cons_self)).2
    have img : List.Forall₂ (Image [n,k,i,t]) [some len,some arg,some zero,some zero] w := h.2.2.1
    change eval w f ≤ 0
    rw [fields img]
    simp only [stronger, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl <;>
      simp [eval,len,arg,zero,upper,balance,Form.mul] at lo ⊢ <;> omega
  · intro e he v w h
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨n,k,i,t,rfl⟩ := four h.1
    have guard := (h.2.1 (upper.offset 1) (List.mem_append_right _ List.mem_cons_self)).2
    have inv := arithmetic (v := [n,k,i,t]) fun g hg =>
      h.2.1 g (List.mem_append_left _ (List.mem_append_right _ hg))
    have img : List.Forall₂ (Image [n,k,i,t]) [some len,some arg,some inc,some add] w := h.2.2.1
    change eval w f ≤ 0
    rw [fields img]
    simp only [stronger, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl <;>
      simp [eval,len,arg,inc,add,upper,balance,Form.mul,Form.offset] at guard inv ⊢ <;> omega

theorem completeExit :
    ∀ f ∈ [target.mul (-1),target], Valid (Failure.finish space domain stronger stopped f) := by
  intro f hf v w h
  obtain ⟨n,k,i,t,rfl⟩ := four h.1
  have same : w = [n,k,i,t] := h.2.2.1
  subst w
  have guard := (h.2.1 (upper.mul (-1)) (List.mem_append_right _ List.mem_cons_self)).2
  have inv := arithmetic (v := [n,k,i,t]) fun g hg =>
    h.2.1 g (List.mem_append_left _ (List.mem_append_right _ hg))
  change eval [n,k,i,t] f ≤ 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl <;> simp [eval,upper,balance,Form.mul,target] at guard inv ⊢ <;> omega

theorem neverLost (budget rounds : Nat) :
    stronger ⊆ prune space domain [edge] budget rounds pool :=
  retain inductiveBasis fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem stoppedPruning : round space domain [edge] 2 survivors = survivors :=
  stable (Nat.le_refl pool.length)

theorem secondRemoval : ∃ q ∈ obligations space domain [edge] afterFirst partialBound,
    ∃ v, Violates q v := by
  apply removed (budget := 2)
  · rw [firstRound]
    exact List.mem_cons_self
  · have done : round space domain [edge] 2 afterFirst = stronger := rfl
    rw [done]
    simp only [stronger, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h|h|h) <;> have e := congrArg Form.coeffs h <;> contradiction

run_meta do
  let query ← readQuery space ``Strength.Affine.allowed ``Strength.Affine.result
  unless query.domain == domain && query.result == [target.mul (-1),target] do
    throwError "different source query"
  let trials := space.directions.flatMap fun f => space.constants.map (f.offset ·)
  unless pool.all (trials ++ space.conserved).contains do
    throwError "not a discovery candidate"
  let .ok p := suggest space query.domain query.result | throwError "no proposal"
  unless p.invariant == stronger && p.rank == upper.mul (-1) && p.second.isNone do
    throwError "unexpected invariant or rank"
  Lean.logInfo m!"entry {repr (diagnose beginBad 1)}, step {repr (diagnose stepBad 2)}, exit {repr (diagnose exitBad 51)}"

end DiscoveryControls
