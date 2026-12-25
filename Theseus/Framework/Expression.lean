import Theseus.Logic.Scalar
import Theseus.Logic.GuardLocal

/-! A read context on the actual machine. A fact names a place in the
translated syntax. Its interpretation supplies a successful lookup *and*
load, so it cannot justify reading a missing, dead or uninitialized place.
The environment is extensible by weakening under additional bindings. -/
namespace Theseus.Framework
open Logic

inductive Place where
  | localVar (id : String)
  | field (id : String)
  deriving DecidableEq

abbrev Bindings := List (Place × Int)

/-- Match the implicit indirection inserted by the frontend. Each original
information record remains a parameter of the semantic premise. -/
def Place.read (p : Program) (m : Memory) (n : Int) : Place → Prop
  | .localVar id => Source.Access m id n
  | .field id => ∀ i j k l t,
    Eval p (.cast i "LValueToRValue" (.member j
      (.unary k "*" false (.cast l "LValueToRValue" (.var t "this"))) id)) m (.num n) m

def Provides (p : Program) (m : Memory) (Γ : Bindings) : Prop :=
  ∀ u n, (u,n) ∈ Γ → u.read p m n

def Read (p : Program) (Γ : Bindings) (e : Expr) (z : Int) : Prop :=
  ∀ m, Provides p m Γ → Eval p e m (.num z) m

variable {p : Program} {m : Memory} {Γ Δ : Bindings} {u : Place}
  {l r e : Expr} {i j k h t : Info} {op id : String} {x y z n : Int}

theorem Provides.empty : Provides p m [] := by simp [Provides]

theorem Provides.cons (a : u.read p m n) (b : Provides p m Γ) :
    Provides p m ((u,n) :: Γ) := by
  intro v x hv
  rcases List.mem_cons.mp hv with e|next
  · cases e; exact a
  · exact b _ _ next

theorem Read.weaken (h : Read p Γ e n) (more : Γ ⊆ Δ) : Read p Δ e n :=
  fun m v => h m (fun a x hx => v a x (more hx))

theorem Read.variable (known : (Place.localVar id,n) ∈ Γ) :
    Read p Γ (.cast i "LValueToRValue" (.var j id)) n := by
  intro m valid
  obtain ⟨a,lookup,load⟩ := valid _ _ known
  exact Eval.cast (Eval.var lookup) (by decide) load

theorem Read.member (known : (Place.field id,n) ∈ Γ) :
    Read p Γ (.cast i "LValueToRValue" (.member j
      (.unary k "*" false (.cast h "LValueToRValue" (.var t "this"))) id)) n :=
  fun _ valid => valid _ _ known i j k h t

theorem Read.lit (val : literal i n = .num n) : Read p Γ (.lit i n) n := by
  intro _ _
  rw [← val]
  exact Eval.lit

theorem Read.binary (plan : Source.Ordinary p i op l r) (left : Read p Γ l x)
    (right : Read p Γ r y)
    (compute : ∀ m, binaryOp m i.ty op (.num x) (.num y) = .ok (m,.num z)) :
    Read p Γ (.binary i op l r) z :=
  fun m valid => Eval.binary (left m valid) (right m valid)
    plan.plan plan.flat plan.scalar (compute m)

theorem Read.add (ty : i.ty = .int) (plan : Source.Ordinary p i "+" l r)
    (left : Read p Γ l x) (right : Read p Γ r y) (bound : Fits (x+y)) :
    Read p Γ (.binary i "+" l r) (x+y) := by
  refine Read.binary plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x+y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bound]
  rfl

theorem Read.sub (ty : i.ty = .int) (plan : Source.Ordinary p i "-" l r)
    (left : Read p Γ l x) (right : Read p Γ r y) (bound : Fits (x-y)) :
    Read p Γ (.binary i "-" l r) (x-y) := by
  refine Read.binary plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x-y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bound]
  rfl

theorem Read.mul (ty : i.ty = .int) (plan : Source.Ordinary p i "*" l r)
    (left : Read p Γ l x) (right : Read p Γ r y) (bound : Fits (x*y)) :
    Read p Γ (.binary i "*" l r) (x*y) := by
  refine Read.binary plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x*y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bound]
  rfl

/-- Match an exact translated binding. Missing entries remain goals. -/
local syntax "cpp_binding" : tactic
macro_rules
| `(tactic| cpp_binding) =>
  `(tactic| (repeat' first | exact List.Mem.head _ | apply List.Mem.tail))

macro "cpp_expression_step" : tactic =>
  `(tactic| first
    | (apply Read.variable; cpp_binding)
    | (apply Read.member; cpp_binding)
    | exact Read.lit rfl
    | apply Read.add rfl ⟨rfl,rfl,rfl⟩
    | apply Read.sub rfl ⟨rfl,rfl,rfl⟩
    | apply Read.mul rfl ⟨rfl,rfl,rfl⟩)

macro "cpp_expression" : tactic => `(tactic| repeat' cpp_expression_step)

end Theseus.Framework
