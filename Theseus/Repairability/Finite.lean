import Theseus.Repairability.Checker
import Theseus.Repairability.Tree

/-! A leaf may depend on many calls, including later calls reached only
under earlier answers. Every internal split must cover the declared domain. -/
namespace Theseus.Repairability

variable {p : Program} {names : List String} {qs : Cases} {view : Lens}
  {domain : List Act} {arity : Nat}

def replayLegs (p : Program) (names : List String) (view : Lens) (arity : Nat)
    (env : Table) (s : State) : List Leg → Option State
  | [] => some s
  | l :: ls => do
    let t ← walk p names view arity s l.path
    let (key,resume) ← view t
    if key = l.key ∧ env.lookup l.key = some l.action then
      let u ← resume l.action
      replayLegs p names view arity env u ls
    else none

def rejects (p : Program) (names : List String) (qs : Cases) (view : Lens)
    (arity : Nat) (env : Table) (trace : Trace) : Bool :=
  match qs[trace.idx]? with
  | none => false
  | some q =>
    match replayLegs p names view arity env q.1 trace.legs with
    | none => false
    | some s =>
      match walk p names view arity s trace.tail with
      | some (.final o) => Interface.wrong q.2 o
      | _ => false

/-- Fuel makes the reflected checker structurally recursive. Running out
    signals failure to certify. No bound is imposed on the replacement. -/
def covers (p : Program) (names : List String) (qs : Cases) (view : Lens)
    (domain : List Act) (arity : Nat) : Nat → Table → ConflictTree → Bool
  | 0, _, _ => false
  | _+1, env, .leaf trace => rejects p names qs view arity env trace
  | n+1, env, .branch k children =>
    domain.all fun a => (domain.zip children).any fun (b,child) =>
      a == b && covers p names qs view domain arity n ((k,a)::env) child

namespace Solution

variable {allowed : Act → Prop} (d : Solution p names qs view allowed)

def agrees (env : Table) := ∀ k a, env.lookup k = some a → d.policy k = a

theorem next {k : Key} {a : Act} {env : Table} (matched : d.agrees env)
    (eq : d.policy k = a) : d.agrees ((k,a) :: env) := by
  intro j b h
  by_cases e : j = k
  · subst j; simpa [eq] using h
  · exact matched _ _ (by simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using h)

theorem legs {env : Table} {s t : State} {z : Int} {ls : List Leg}
    (h : d.agrees env) (r : d.R s z)
    (check : replayLegs p names view arity env s ls = some t) : d.R t z := by
  induction ls generalizing s with
  | nil => simp [replayLegs] at check; subst t; exact r
  | cons l ls ih =>
    simp only [replayLegs, Bind.bind, Option.bind_eq_some_iff] at check
    obtain ⟨u,path,⟨k,resume⟩,call,check⟩ := check
    split at check
    · rename_i cond
      obtain ⟨rfl,look⟩ := cond
      obtain ⟨v,act,rv⟩ := d.apply (d.walk r path) call
      rw [h _ _ look] at act
      exact ih rv (by simpa [act] using check)
    · contradiction

theorem rejects_false {env : Table} {trace : Trace} (h : d.agrees env)
    (check : rejects p names qs view arity env trace = true) : False := by
  unfold rejects at check
  split at check
  · contradiction
  rename_i q idx
  split at check
  · contradiction
  rename_i s legs
  split at check
  · rename_i o path
    have endEq := d.finish (d.walk (d.legs h (d.start q (List.mem_of_getElem? idx)) legs) path)
    simp [endEq, Interface.wrong] at check
  · contradiction

theorem notCovered (d : Solution p names qs view (fun a => a ∈ domain))
    {env : Table} {n : Nat} {tree : ConflictTree} (h : d.agrees env)
    (cert : covers p names qs view domain arity n env tree = true) : False := by
  induction n generalizing env tree with
  | zero => contradiction
  | succ n ih =>
    cases tree with
    | leaf t => exact d.rejects_false h (trace := t) (arity := arity) cert
    | branch k children =>
      have hit := List.all_eq_true.mp cert (d.policy k) (d.legal k)
      obtain ⟨⟨_,child⟩,_,ok⟩ := List.any_eq_true.mp hit
      exact ih (tree := child) (d.next (k := k) h rfl) (Bool.and_eq_true_iff.mp ok).2

end Solution

theorem fixedPath {allowed : Act → Prop} (arity : Nat) (trace : Trace)
    (cert : rejects p names qs view arity [] trace = true) :
    Impossible p names qs view allowed := by
  apply ruleOut
  intro d
  exact d.rejects_false (by simp [Solution.agrees]) cert

theorem noTable (arity fuel : Nat) (tree : ConflictTree)
    (cert : covers p names qs view domain arity fuel [] tree = true) :
    Impossible p names qs view (fun a => a ∈ domain) := by
  apply ruleOut
  intro d
  exact d.notCovered (by simp [Solution.agrees]) cert

end Theseus.Repairability
