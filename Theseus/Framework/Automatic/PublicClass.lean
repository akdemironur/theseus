import Theseus.Framework.Automatic.ScalarMode

/-! A class contract specifies the public state changes and lifetime charge.
The implementation supplies the hidden resources and proves each operation
for arbitrary positions, states, callers and continuations. -/
noncomputable section
namespace Theseus.Framework.Automatic.Class
open Logic Logic.Indexed Iris

variable {σ : Type}

structure Object (σ : Type) where
  id : String
  root : Nat
  model : σ

structure Shape (σ : Type) where
  name : String
  ctor : String
  dtor : String
  initial : Nat → σ
  reserve : Nat
  members : Nat → σ → List Nat
  cleanup : σ → Nat

def Shape.owned (D : Shape σ) (a : Object σ) := a.root :: D.members a.root a.model

/-- Only the ownership and validity laws are abstract. The visible binding,
allocation range and costs remain reducible during caller verification. -/
structure Realization (D : Shape σ) where
  resource : GName → Object σ → Assertion
  valid : Memory → Object σ → Prop
  active : ∀ {m a}, valid m a → ∃ b, m.blocks[a.root]? = some (some b) ∧ b.phase = .live
  present : ∀ {m a j}, valid m a → j ∈ D.owned a → ∃ b, m.blocks[j]? = some (some b)
  keep : ∀ {m out a}, valid m a → (∀ j ∈ D.owned a, out.blocks[j]? = m.blocks[j]?) →
    out.blocks[0]? = some none → out.constantFloor = none → valid out a

variable {D : Shape σ}

def table (V : Realization D) : Table (Object σ) where
  id := Object.id
  root := Object.root
  owned := D.owned
  dtor _ := some D.dtor
  resource := V.resource
  valid := V.valid
  cost a := D.cleanup a.model
  contains _ := .head _
  active := V.active
  present := V.present
  keep := V.keep

structure Unary (σ : Type) where
  name : String
  allowed : σ → Int → Bool
  result : σ → Int → Value
  update : Nat → σ → Int → σ
  cost : σ → Int → Nat

structure Observer (σ : Type) where
  name : String
  allowed : σ → Bool
  result : σ → Value
  cost : σ → Nat

structure DefaultCtor (p : Program) (V : Realization D) : Prop where
  start : ∀ {i : Info} {n : Nat} {id : String},
    i.ty = .record D.name → n + D.reserve ≤ 2^31 →
    (table V).Introduction p n
      (.seq [.decl ⟨id,.record D.name,false⟩ (.construct i D.ctor [])])
      ⟨id,n,D.initial n⟩ D.reserve

structure IntCall (p : Program) (V : Realization D) (act : Unary σ) : Prop where
  invoke : ∀ {i l : Info} {id pos arg : String} {a : Object σ} {n : Nat} {x : Int},
    Fits x → act.allowed a.model x = true → n + act.cost a.model x ≤ 2^31 →
    (table V).Operation p id a n
      (.call i act.name [.unary ⟨.ptr (.record D.name),.prvalue,pos⟩ "&" false (.var l id),
        .lit ⟨.int,.prvalue,arg⟩ x])
      (act.result a.model x) {a with model := act.update n a.model x} (act.cost a.model x)

structure Query (p : Program) (V : Realization D) (op : Observer σ) : Prop where
  inspect : ∀ {i l : Info} {id pos arg : String} {a : Object σ} {n : Nat},
    op.allowed a.model = true → n + op.cost a.model ≤ 2^31 →
    (table V).Operation p id a n
      (.call i op.name [.unary ⟨.ptr (.record D.name),.prvalue,pos⟩ "&" false
        (.cast ⟨.record D.name,.lvalue,arg⟩ "NoOp" (.var l id))])
      (op.result a.model) a (op.cost a.model)

attribute [cpp_operation] DefaultCtor.start IntCall.invoke Query.inspect

end Theseus.Framework.Automatic.Class

namespace Theseus.Framework.Automatic.Class

/-- An existential class goal still requires a concrete representation.
The four obligations share exactly one witness and linked program. -/
theorem assemble {σ : Type} {D : Shape σ} {op : Unary σ} {obs : Observer σ}
    {h p : Program} (_link : Header.Linked h p) (view : Realization D)
    (cleanup : WithInt p (table view)) (initial : DefaultCtor p view)
    (update : IntCall p view op) (inspect : Query p view obs) :
    ∃ V : Realization D, WithInt p (table V) ∧ DefaultCtor p V ∧ IntCall p V op ∧ Query p V obs :=
  ⟨view,cleanup,initial,update,inspect⟩

open Lean Meta Elab Tactic

@[tactic cppEnterUsing] def enterClass : Tactic := fun stx => withMainContext do
  let_expr Exists domain _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  unless domain.isAppOf ``Realization do throwUnsupportedSyntax
  let link : Term := ⟨stx[2]⟩
  evalTactic (← `(tactic| refine assemble $link ?view ?cleanup ?initial ?update ?inspect))

end Theseus.Framework.Automatic.Class
