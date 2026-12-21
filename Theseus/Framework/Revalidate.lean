import Theseus.Framework.Binding

/-! A bounded proof plan for local replay. A plan can read a selected
    subtree, a full method lookup, a record lookup or an ordered rule
    table. Products retain all reads. Revalidation compares those inputs
    without repeating candidate selection. The meaning of a local law
    is parameterized only by its typed answer and fixed local arguments.
    Fresh program-specific links are supplied at the point of use. -/
namespace Theseus.Framework.Revalidate

/-- Parameters include the local IDs that are absent from Signature.
    The requested position and uniqueness guard exclude a competing row. -/
structure Focus where
  key : String
  params : List Param
  signature : Signature
  node : Occurrence.Node

def focus (p : Program) (key : String) (pos : Nat) (path : List Nat) : Option Focus := do
  let f ← p.funcs[pos]?
  guard (f.name == key)
  guard ((p.funcs.filter (·.name == key)).length == 1)
  let node ← (Occurrence.Node.stmt f.body).atPath path
  return ⟨key,f.params,⟨f.params.map (fun x => (x.ty,x.isRef)),f.result,
    f.nonThrowing,p.constantFns.contains key⟩,node⟩

/-- A successful focus denotes the only same-key definition at the
    actual position, with the recorded parameters, signature and path. -/
theorem focus_at {p : Program} {key : String} {i : Nat} {path : List Nat} {view : Focus}
    (root : Lean.Name) (h : focus p key i path = some view) :
    ∃ a : Occurrence.At p ⟨root,path⟩ key view.signature i view.node,
      view.key = key ∧ a.decl.fn.params = view.params ∧
      p.funcs.filter (·.name == key) = [a.decl.fn] := by
  cases pos : p.funcs[i]? with
  | none => simp [focus,pos] at h
  | some f =>
    by_cases named : f.name = key
    · by_cases one : (p.funcs.filter (·.name == key)).length = 1
      · have mem : f ∈ p.funcs.filter (·.name == key) :=
          List.mem_filter.mpr ⟨List.mem_of_getElem? pos,by simp [named]⟩
        have rows : p.funcs.filter (·.name == key) = [f] := by
          obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp one
          rw [eq] at mem
          rw [eq,List.mem_singleton.mp mem]
        have found : p.funcs.find? (·.name == key) = some f := by
          rw [← List.head?_filter,rows]
          rfl
        cases selected : (Occurrence.Node.stmt f.body).atPath path with
        | none => simp [focus,guard,pos,named,rows,selected] at h
        | some n =>
          simp [focus,guard,pos,named,rows,selected] at h
          subst view
          exact ⟨⟨⟨key,f,found⟩,rfl,pos,rfl,selected⟩,rfl,rfl,rows⟩
      · simp [focus,guard,pos,named,one] at h; cases h
    · simp [focus,guard,pos,named] at h; cases h

/-- The resource role and binder indices are local to a proof schema.
    Concrete memories, hypotheses and generations are checked separately
    as typed arguments. -/
inductive Access where
  | read | write | consume | restore
  deriving DecidableEq, Repr

inductive Exit where
  | fall | value | exception | terminate
  deriving DecidableEq, Repr

structure Task where
  mode : Lean.Name
  inputs : List Nat
  resources : List (Nat × Access)
  lifetime : List String
  exits : List Exit
  slots : Nat
  deriving DecidableEq, Repr

structure Candidate where
  law : Lean.Name
  task : Task
  priority : Nat
  cost : Nat
  deriving DecidableEq, Repr

structure Policy where
  rules : List Candidate
  disabled : List Lean.Name
  fuel : Nat
  deriving DecidableEq, Repr

private def Policy.prefer (cfg : Policy) (task : Task) (best : Option Candidate) (x : Candidate) :=
  if x.task ≠ task ∨ x.law ∈ cfg.disabled then best else
  match best with
  | none => some x
  | some prior =>
    if prior.priority < x.priority ∨
      (prior.priority = x.priority ∧ x.cost < prior.cost) then some x else best

/-- Prefer higher priority, then lower cost, then earlier registration.
    Refuse to select a winner if the budget cannot cover the table. -/
def Policy.choose (cfg : Policy) (wanted : Task) : Option Candidate :=
  if cfg.rules.length > cfg.fuel then none else cfg.rules.foldl (cfg.prefer wanted) none

theorem Policy.exhausted {cfg : Policy} (short : cfg.fuel < cfg.rules.length) (wanted : Task) :
    cfg.choose wanted = none := ite_eq_left short

/-- The returned rule is in the active table, has the requested
    ownership and effect signature and was not disabled. -/
theorem Policy.selected {cfg : Policy} {task : Task} {c : Candidate}
    (picked : cfg.choose task = some c) :
    c ∈ cfg.rules ∧ c.task = task ∧ c.law ∉ cfg.disabled := by
  unfold choose at picked
  split at picked
  · contradiction
  · let admissible := fun best : Option Candidate =>
      ∀ x, best = some x → x ∈ cfg.rules ∧ x.task = task ∧ x.law ∉ cfg.disabled
    have go (xs : List Candidate) (sub : xs ⊆ cfg.rules)
        (best : Option Candidate) (ok : admissible best) :
        admissible (xs.foldl (cfg.prefer task) best) := by
      induction xs generalizing best with
      | nil => exact ok
      | cons x xs ih =>
        apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        by_cases bad : x.task ≠ task ∨ x.law ∈ cfg.disabled
        · simpa only [prefer,ite_eq_left bad] using ok
        · have keep : admissible (some x) := by
            intro y eq
            obtain rfl := Option.some.inj eq
            exact ⟨sub (.head _),Classical.byContradiction fun ne => bad (.inl ne),fun h => bad (.inr h)⟩
          cases best with
          | none => simpa only [prefer,ite_eq_right bad] using keep
          | some y =>
            simp only [prefer,ite_eq_right bad]
            split <;> assumption
    exact go cfg.rules (fun _ h => h) none (by intro _ h; cases h) c picked

/-- A finite syntax tree. Each search leaf has its own rigid goal.
    Negative method lookups are first-class reads. -/
inductive Plan where
  | site (key : String) (pos : Nat) (path : List Nat)
  | call (key : String)
  | layout (owner : String)
  | search (task : Task)
  | both (left right : Plan)

structure World (Δ : Type) where
  program : Program
  policy : Policy
  args : Δ
  substitution : List (Option (String × Ty))

def World.Settled (w : World Δ) : Prop :=
  ∀ x ∈ w.substitution, x ≠ none

namespace Plan
variable {Δ : Type}

def Answer : Plan → Type
  | .site .. => Option Focus
  | .call _ => Binding.Read
  | .layout _ => List Record
  | .search _ => Option Candidate
  | .both l r => l.Answer × r.Answer

def Inputs : Plan → Type
  | .site .. => Option Focus
  | .call _ => Binding.Read
  | .layout _ => List Record
  | .search _ => Policy
  | .both l r => l.Inputs × r.Inputs

/-- Read only the values needed for validation. In particular there
    is no candidate scoring in this operation. -/
def capture (w : World Δ) : (p : Plan) → p.Inputs
  | .site key i path => focus w.program key i path
  | .call key => Binding.read w.program key
  | .layout name => w.program.records.filter (·.name == name)
  | .search _ => w.policy
  | .both l r => (capture w l,capture w r)

def resolve (w : World Δ) : (p : Plan) → p.Answer
  | .site key i path => focus w.program key i path
  | .call key => Binding.read w.program key
  | .layout name => w.program.records.filter (·.name == name)
  | .search task => w.policy.choose task
  | .both l r => (resolve w l,resolve w r)

def Complete : (p : Plan) → p.Answer → Prop
  | .site .., answer => Option.isSome answer = true
  | .call _, _ => True
  | .layout _, rows => List.length rows = 1
  | .search _, answer => Option.isSome answer = true
  | .both l r, answer => l.Complete answer.1 ∧ r.Complete answer.2

/-- No missing branch of the trace can be encoded. Even a negative
    lookup records the complete (possibly empty) list. -/
theorem coverage (p : Plan) {v w : World Δ} (same : p.capture v = p.capture w) :
    p.resolve v = p.resolve w := by
  induction p with
  | site | call | layout => exact same
  | search task =>
    exact congrArg (fun cfg : Policy => cfg.choose task) same
  | both l r left right =>
    exact Prod.ext (left (congrArg Prod.fst same)) (right (congrArg Prod.snd same))

/-- The premise and conclusion families are fixed by the consumer.
    They cannot access any other part of the old or new world. -/
structure Law (Δ : Type) (p : Plan) where
  premise : Δ → Prop
  result : Δ → p.Answer → Prop

structure Receipt (Δ : Type) (p : Plan) where
  args : Δ
  substitution : List (Option (String × Ty))
  inputs : p.Inputs
  answer : p.Answer

variable {p : Plan} {law : Law Δ p} {v w : World Δ} {r : Receipt Δ p}

structure Checked (law : Law Δ p) (v : World Δ) (r : Receipt Δ p) : Prop where
  sealed : v.Settled
  binds : v.args = r.args
  subst : v.substitution = r.substitution
  reads : p.capture v = r.inputs
  fresh : p.resolve v = r.answer
  complete : p.Complete r.answer
  proof : law.premise r.args → law.result r.args r.answer

/-- This is the entire validation predicate. Neither proof search nor
    the current conclusion is a field of this check. -/
structure Matches (w : World Δ) (r : Receipt Δ p) : Prop where
  sealed : w.Settled
  binds : w.args = r.args
  subst : w.substitution = r.substitution
  reads : p.capture w = r.inputs

theorem Checked.revalidate (h : Checked law v r) (now : Matches w r) :
    Checked law w r :=
  ⟨now.sealed,now.binds,now.subst,now.reads,
    (p.coverage (now.reads.trans h.reads.symm)).trans h.fresh,h.complete,h.proof⟩

/-- Expose the stored proof under the final substitution. This projection
    avoids reducing a fresh search to use the selected rule. -/
theorem Checked.use (h : Checked law v r) (now : Matches w r)
    (facts : law.premise w.args) :
    p.resolve w = r.answer ∧ p.Complete r.answer ∧ law.result w.args r.answer := by
  have current := h.revalidate now
  rw [current.binds] at facts ⊢
  exact ⟨current.fresh,current.complete,current.proof facts⟩

theorem Checked.reconstruct (h : Checked law v r) (now : Matches w r)
    (facts : law.premise w.args) :
    p.resolve w = r.answer ∧ p.Complete (p.resolve w) ∧ law.result w.args (p.resolve w) := by
  have current := h.revalidate now
  rw [current.fresh,current.binds]
  rw [current.binds] at facts
  exact ⟨rfl,current.complete,current.proof facts⟩

theorem Checked.invalidate (h : Checked law v r) (changed : p.resolve w ≠ r.answer) :
    ¬ Matches w r := fun now => changed (h.revalidate now).fresh

theorem Matches.fixed (now : Matches w r) (pending : none ∈ w.substitution) :
    False := now.sealed none pending rfl

end Plan
end Theseus.Framework.Revalidate
