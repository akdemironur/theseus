import Theseus.Repairability.Contract
import Theseus.Repairability.Transfer
import Theseus.Interface.Execution

/-! The search program supplies only path indices. Replay proves a theorem
about every admissible replacement in the unrestricted C++ transition system. -/
namespace Theseus.Repairability
open Logic Interface

variable {p : Program} {names : List String} {qs : Cases} {view : Lens}
  {allowed : Act → Prop} {s t : State} {z : Int}

theorem returnsAlong (h : Returns p s z) (path : Reaches p .all s t) : Returns p t z := by
  induction path with
  | refl => exact h
  | cons step _ ih =>
    apply ih
    have seg := complete h
    unfold To at seg
    generalize e : ([] : List RollbackTrace.Event) = events at seg
    cases seg with
    | refl => cases step
    | next _ advance =>
      have next := advance _ step
      have e' := (List.append_eq_nil_iff.mp e.symm).2
      rw [e'] at next
      exact To.sound next

/-- Abstract any successful implementation to a shared table. The relation
    R is an induction hypothesis on caller states, not a search result. -/
structure Solution (p : Program) (names : List String) (qs : Cases) (view : Lens)
    (allowed : Act → Prop) where
  policy : Key → Act
  legal : ∀ k, allowed (policy k)
  R : State → Int → Prop
  start : ∀ q ∈ qs, R q.1 q.2
  step : ∀ {s t z}, R s z → view s = none → stable names s = true →
    ∀ arity, t ∈ (successors p arity s).1 → R t z
  apply : ∀ {s z key resume}, R s z → view s = some (key,resume) →
    ∃ t, resume (policy key) = some t ∧ R t z
  finish : ∀ {o z}, R (.final o) z → o = .normal z

theorem ruleOut (no : Solution p names qs view allowed → False) :
    Impossible p names qs view allowed := by
  classical
  intro body _ h correct
  obtain ⟨active,init,step,actions⟩ := h
  let choose := fun k => Classical.choose (actions k)
  have ok := fun k => Classical.choose_spec (actions k)
  apply no
  refine ⟨choose, fun k => (ok k).1,
    fun s z => active s ∧ Returns (replaceBodies p names body) s z,
    fun q mem => ⟨init q mem, correct q mem⟩, ?_, ?_, ?_⟩
  · rintro s t z ⟨act,good⟩ notCall stableStep arity mem
    have advance := transfer stableStep mem body
    exact ⟨step _ _ act notCall advance,returnsAlong good (.cons advance .refl)⟩
  · rintro s z key resume ⟨act,good⟩ eq
    obtain ⟨t,resp,active',k,vs,m,n,rfl,reach,normalize⟩ := (ok key).2 _ _ act eq
    exact ⟨_,resp,active',normalize z (returnsAlong good reach)⟩
  · rintro o z ⟨_,good⟩
    exact onlyFinal .refl (complete good)

def walk (p : Program) (names : List String) (view : Lens) (arity : Nat)
    (s : State) : List Nat → Option State
  | [] => some s
  | i :: is => do
    if (view s).isSome || !stable names s then none else
      let t ← (successors p arity s).1[i]?
      walk p names view arity t is

variable {arity : Nat} {path : List Nat}

theorem Solution.walk (d : Solution p names qs view allowed)
    (r : d.R s z) (w : Repairability.walk p names view arity s path = some t) :
    d.R t z := by
  induction path generalizing s with
  | nil => simp [Repairability.walk] at w; subst t; exact r
  | cons i is ih =>
    cases h : view s with
    | some => simp [Repairability.walk,h] at w
    | none =>
      cases e : stable names s with
      | false => simp [Repairability.walk,h,e] at w
      | true =>
        cases g : (successors p arity s).1[i]? with
        | none => simp [Repairability.walk,h,e,g] at w
        | some u =>
          exact ih (d.step r h e arity (List.mem_of_getElem? g))
            (by simpa [Repairability.walk,h,e,g] using w)

/-- Check a path to the proposed call and a path from its resumption.
    The answer in the second path can be a symbolic, unbounded integer. -/
def evaluate (p : Program) (names : List String) (qs : Cases) (view : Lens)
    (arity idx : Nat) (before after : List Nat) (key : Key) (a : Act) :
    Option (Outcome × Int) := do
  let q ← qs[idx]?
  let s ← walk p names view arity q.1 before
  let (k,resume) ← view s
  if k = key then
    let u ← resume a
    let .final o ← walk p names view arity u after | none
    return (o,q.2)
  else none

theorem Solution.eval (d : Solution p names qs view allowed)
    {idx : Nat} {before after : List Nat} {key : Key} {o : Outcome}
    (path : evaluate p names qs view arity idx before after key (d.policy key) = some (o,z)) :
    o = .normal z := by
  simp only [evaluate, Bind.bind, Option.bind_eq_some_iff] at path
  obtain ⟨q,hq,s,hs,⟨k,resume⟩,hk,path⟩ := path
  by_cases eq : k = key
  · subst k
    obtain ⟨u,hu,ru⟩ := d.apply (d.walk (d.start q (List.mem_of_getElem? hq)) hs) hk
    cases ht : Repairability.walk p names view arity u after with
    | none => simp [hu,ht] at path
    | some t =>
      cases t with
      | live => simp [hu,ht] at path
      | final out =>
        simp [hu,ht] at path
        exact path.1 ▸ path.2 ▸ d.finish (d.walk ru ht)
  · simp [eq] at path

theorem direct (d : Solution p names qs view (fun a => a.2 = []))
    (idx : Nat) (before after : List Nat) (key : Key)
    (path : ∀ n : Int, evaluate p names qs view arity idx before after key (n,[]) =
      some (.normal n,z)) : (d.policy key).1 = z := by
  have step := path (d.policy key).1
  have eq : ((d.policy key).1,([] : List Int)) = d.policy key := Prod.ext rfl (d.legal key).symm
  rw [eq] at step
  exact Outcome.normal.inj (d.eval step)

end Theseus.Repairability
