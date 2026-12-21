import Theseus.Framework.Structural
import Theseus.Logic.IndexedRules

/-! A directional interface to an open indexed rule. A structural
description or a public representation supplies both the physical
predicate and the resource. The proof of an operation must account for
both, including the actual exit, event word and block growth. -/
noncomputable section
namespace Theseus.Framework.Refinement
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {γ : GName} {p : Program} {st : State} {m out : Memory}
  {k : Code} {vs : Stack} {Q : Ensures}

structure Model (α : Type) where
  valid : Memory → α → Prop
  own : GName → α → Assertion

def Model.ofDescription (d : Structural.Description α) : Model α :=
  ⟨fun m x => (d x).Valid m, fun γ x => (d x).issued γ⟩

/-- A retired slot is an explicit tombstone. An out-of-bounds index
does not witness retirement. -/
def status (m : Memory) (j : Nat) : Option Phase → Prop
  | none => m.blocks[j]? = some none
  | some ph => ∃ b, m.blocks[j]? = some (some b) ∧ b.phase = ph

structure Transition where
  block : Nat
  before : Option Phase
  after : Option Phase

def Transition.Holds (t : Transition) (m out : Memory) :=
  status m t.block t.before ∧ status out t.block t.after

structure Operation (α β : Type) where
  input : Model α
  output : Model β
  relates : α → β → Prop
  reply : α → β → Exit
  word : α → β → Word
  charge : α → Nat
  phases : α → β → List Transition
  effect : α → β → Memory → Memory → Prop

namespace Operation

variable {op : Operation α β} {x : α} {y : β}

/-- The effect retains the operation-specific footprint. The list of
tracked phases is a projection and need not cover the whole memory. -/
structure Facts (op : Operation α β) (x : α) (y : β) (m : Memory) (e : Exit)
    (out : Memory) (w : Word) : Prop where
  accepted : op.relates x y
  result : e = op.reply x y
  events : w = op.word x y
  size : out.blocks.size = m.blocks.size + op.charge x
  valid : op.output.valid out y
  transitions : ∀ t ∈ op.phases x y, t.Holds m out
  physical : op.effect x y m out

def result (op : Operation α β) (γ : GName) (x : α) (m : Memory) (y : β) : Ensures :=
  fun e out w => iprop(⌜op.Facts x y m e out w⌝ ∗ op.output.own γ y)

def possible (op : Operation α β) (γ : GName) (x : α) (m : Memory) : Ensures :=
  fun e out w => iprop(∃ y, op.result γ x m y e out w)

/-- Directional checking needs no uniqueness premise. The source may
return an existential, as with the backing array of an expired borrow. -/
structure Checked (op : Operation α β) (γ : GName) (p : Program) (st : State)
    (m : Memory) (x : α) (k : Code) (vs : Stack) : Prop where
  valid : op.input.valid m x
  rule : Rule γ p st m (op.input.own γ x) k vs (op.possible γ x m)

/-- Lift a concrete indexed rule with a known witness. Branches with
different witnesses can instead prove the existential in Checked.rule. -/
theorem check (valid : op.input.valid m x)
    {R : Exit → Memory → Word → Prop}
    (raw : Rule γ p st m (op.input.own γ x) k vs
      (fun e out w => iprop(⌜R e out w⌝ ∗ op.output.own γ y)))
    (proof : ∀ e out w, R e out w → op.Facts x y m e out w) :
    op.Checked γ p st m x k vs := by
  refine ⟨valid, raw.consequence .rfl ?_⟩
  intro e out w
  unfold possible result
  iintro ⟨%r,H⟩
  iexists y
  iframe H
  ipureintro
  exact proof e out w r

def Functional (rel : α → β → Prop) : Prop :=
  ∀ ⦃x a b⦄, rel x a → rel x b → a = b

structure Synthesis (rel : α → β → Prop) where
  choose : α → β
  sound : ∀ x, rel x (choose x)
  unique : Functional rel

theorem Checked.synthesize (checked : op.Checked γ p st m x k vs)
    (plan : Synthesis op.relates) :
    Rule γ p st m (op.input.own γ x) k vs (op.result γ x m (plan.choose x)) := by
  refine checked.rule.consequence .rfl ?_
  intro e out w
  unfold possible result
  iintro ⟨%y,%facts,H⟩
  have eq := plan.unique facts.accepted (plan.sound x)
  subst y
  iframe H
  ipureintro
  exact facts

/-- Return to an arbitrary postcondition without synthesizing an output. -/
theorem Checked.escape (checked : op.Checked γ p st m x k vs)
    (post : ∀ y e out w, op.Facts x y m e out w → iprop(op.output.own γ y ⊢ Q e out w)) :
    Rule γ p st m (op.input.own γ x) k vs Q := by
  refine checked.rule.consequence .rfl ?_
  intro e out w
  unfold possible result
  iintro ⟨%y,%facts,H⟩
  iapply post y e out w facts $$ H

end Operation

/-- The provider fixes the permissions and the reassembly law. The
client may return a different logical value. -/
structure Loan (α : Type) where
  full : α → Assertion
  part : α → Assertion
  expose : ∀ x, iprop(full x ⊢ part x ∗ ∀ y, part y -∗ full y)

namespace Loan
variable {x y : α}

def close (loan : Loan α) : Assertion := iprop(∀ y, loan.part y -∗ loan.full y)

/-- Frame the linear closure across the body. The resumed continuation
gets the full resource only after the body returns its part. -/
theorem use (loan : Loan α)
    (body : Rule γ p st m (loan.part x) k vs
      (fun e out w => iprop(Q e out w ∗ loan.part y))) :
    Rule γ p st m (loan.full x) k vs (fun e out w => iprop(Q e out w ∗ loan.full y)) := by
  refine (body.frame loan.close).consequence (loan.expose x) ?_
  intro e out w
  unfold close
  iintro ⟨⟨R,H⟩,K⟩
  ihave F := K $$ %y H
  iframe

theorem update (loan : Loan α)
    (body : heap γ m ∗ loan.part x ⊢ |==> (heap γ out ∗ loan.part y)) :
    heap γ m ∗ loan.full x ⊢ |==> (heap γ out ∗ loan.full y) := by
  iintro ⟨W,F⟩
  ihave ⟨H,K⟩ := loan.expose x $$ F
  imod body $$ [$W $H] with ⟨W,H⟩
  ihave F := K $$ %y H
  imodintro
  iframe
end Loan
end Theseus.Framework.Refinement
