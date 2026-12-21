import Theseus.Framework.JointLoop
import Theseus.Framework.Revalidate

/-! Version one of the local dependency record. A source occurrence belongs to
a selected definition. The role index fixes what evidence may be read there.
In particular a missing call is a checked empty lookup, and an effect records
a transition with both its stores and its support obligations. -/
namespace Theseus.Framework.Dependencies
open JointLoop Revalidate

variable {p q : Program} {o : Occurrence} {key : String} {r : Binding.Read}
  {Δ σ α β : Type} {D : Model σ α β} {site : Site p} {γ : Iris.GName}
  {z t : Cursor σ α} {u v w : Memory} {plan : Plan} {world : World Δ}
  {receipt : Plan.Receipt Δ plan}

/-- Follow the translator's optional outer sequence. -/
def loopOccurrence (root : Lean.Name) (s : Site p) : Occurrence :=
  ⟨root,match s.source.fn.body with
    | .block _ => [s.pos.index]
    | _ => [0,s.pos.index]⟩

/-- A read projection has to identify one actual site in its plan. -/
def Uses (key : String) (path : List Nat) : Plan → Prop
  | .site name _ pos => key = name ∧ path = pos
  | .both l r => Uses key path l ∨ Uses key path r
  | _ => False

/-- Validate each input in its own vocabulary. This does not score
candidates, and a call read retains the whole list even for absences. -/
def Reads (world : World Δ) : (p : Plan) → p.Inputs → Prop
  | .site k i path, view => focus world.program k i path = view ∧ view.isSome = true
  | .call k, row => row.key = k ∧ Binding.Holds world.program row
  | .layout owner, rows => world.program.records.filter (·.name == owner) = rows ∧ rows.length = 1
  | .search _, cfg => world.policy = cfg
  | .both l r, pair => Reads world l pair.1 ∧ Reads world r pair.2

theorem Reads.capture {inputs : plan.Inputs} (h : Reads world plan inputs) :
    plan.capture world = inputs := by
  induction plan with
  | site | layout => exact h.1
  | call name =>
    have eq := h.2.exactRead
    rw [h.1] at eq
    exact eq
  | search => exact h
  | both _ _ left right => exact Prod.ext (left h.1) (right h.2)

inductive Role (p : Program) where
  | lookup (read : Binding.Read)
  | replay {Δ : Type} (world : World Δ) {plan : Plan} (receipt : Plan.Receipt Δ plan)
  | advance {σ α β : Type} (D : Model σ α β) (γ : Iris.GName) (s : Site p)
      (z : Cursor σ α) (u v : Memory) (t : Cursor σ α) (w : Memory)
  | stop {σ α β : Type} (D : Model σ α β) (γ : Iris.GName) (s : Site p)
      (z : Cursor σ α) (u v : Memory)

def Role.Valid (o : Occurrence) (key : String) : Role p → Prop
  | .lookup row => (row.key = key ∨ row.functions = []) ∧ Binding.Holds p row
  | .replay world (plan := plan) receipt =>
    world.program = p ∧ Uses key o.path plan ∧ world.Settled ∧
    world.args = receipt.args ∧ world.substitution = receipt.substitution ∧
    Reads world plan receipt.inputs
  | .advance D γ s z u v t w =>
    key = s.source.key ∧ o = loopOccurrence o.root s ∧ D.Joint γ s z u v t w
  | .stop D γ s z u v =>
    key = s.source.key ∧ o = loopOccurrence o.root s ∧ D.Stop γ s z u v

def Located (p : Program) (o : Occurrence) (key : String) : Prop :=
  ∃ d : Definition p, d.key = key ∧ ∃ n, (Occurrence.Node.stmt d.fn.body).atPath o.path = some n

structure Fact (version : Nat) (p : Program) (o : Occurrence) (key : String) (role : Role p) : Prop where
  format : version = 1
  origin : Located p o key
  evidence : role.Valid o key

theorem declaration (root : Lean.Name) (d : Definition p)
    (bound : Binding.Holds p r) (kind : r.key = d.key ∨ r.functions = []) :
    Fact 1 p ⟨root,[]⟩ d.key (.lookup r) :=
  ⟨rfl,⟨d,rfl,_,rfl⟩,kind,bound⟩

theorem Fact.binding (fact : Fact 1 p o key (.lookup r)) : Binding.Holds p r :=
  fact.evidence.2

theorem Fact.absent (fact : Fact 1 p o key (.lookup r)) (empty : r.functions = []) :
    p.funcs.find? (·.name == r.key) = none ∧
    p.funcs.any (fun f => f.name == r.key && f.nonThrowing) = false :=
  fact.binding.absent empty

/-- The second consumer checks the entire new read, including changes
to same-name alternatives and the constant-function bit. -/
theorem Fact.refresh (fact : Fact 1 p o key (.lookup r))
    (same : Binding.read q r.key = Binding.read p r.key) : Binding.Holds q r := by
  have exactRow := same.trans fact.binding.exactRead
  exact ⟨congrArg Binding.Read.functions exactRow,congrArg Binding.Read.constant exactRow⟩

theorem Fact.matches (fact : Fact 1 p o key (.replay world receipt)) :
    Plan.Matches world receipt := by
  obtain ⟨_,_,fixed,args,subst,reads⟩ := fact.evidence
  exact ⟨fixed,args,subst,Reads.capture reads⟩

private theorem loopLocated (root : Lean.Name) (s : Site p) :
    Located p (loopOccurrence root s) s.source.key := by
  refine ⟨s.source,rfl,.stmt s.pos.statement,?_⟩
  rcases s.pos.body with h | h <;>
    simp [loopOccurrence,h,Occurrence.Node.atPath,Occurrence.Node.edge,s.pos.found]

theorem advance (root : Lean.Name) (laws : D.Laws γ site)
    (edge : D.plan.Advanced z u v t w) :
    Fact 1 p (loopOccurrence root site) site.source.key (.advance D γ site z u v t w) :=
  ⟨rfl,loopLocated root site,rfl,rfl,laws.advance edge⟩

theorem Fact.charge (fact : Fact 1 p o key (.advance D γ site z u v t w)) :
    D.Charge z u v t w := fact.evidence.2.2.charge

theorem Fact.ownership (fact : Fact 1 p o key (.advance D γ site z u v t w)) :
    D.Ownership γ z u v t w := fact.evidence.2.2.ownership

theorem Fact.remaining (fact : Fact 1 p o key (.advance D γ site z u v t w)) :
    D.plan.Live t w := fact.evidence.2.2.remaining

theorem stop (root : Lean.Name) (laws : D.Laws γ site)
    (seen : D.plan.Seen z u false v) :
    Fact 1 p (loopOccurrence root site) site.source.key (.stop D γ site z u v) :=
  ⟨rfl,loopLocated root site,rfl,rfl,laws.stop seen⟩

theorem Fact.stopped (fact : Fact 1 p o key (.stop D γ site z u v)) :
    D.Stop γ site z u v := fact.evidence.2.2

end Theseus.Framework.Dependencies
