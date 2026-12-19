import Theseus.Framework.Integral
import Theseus.Framework.Expression

namespace Theseus.Framework.Integral
open Logic

/-- Scalar contexts and receiver projections have different lookup
premises. Their arithmetic rules need the same polymorphic evaluation. -/
structure Reader (p : Program) where
  read : Expr → Int → Prop
  premise : Memory → Prop
  checked : ∀ {e n}, read e n ↔ ∀ m, premise m → Eval p e m (.num n) m

variable {p : Program} {i : Info} {e l r : Expr} {x y z : Int}

def Reader.scalar (p : Program) (Γ : Source.Context) : Reader p :=
  ⟨Source.Reads p Γ, fun m => ∀ id n, Γ id n → Source.Access m id n, .rfl⟩

def Reader.places (p : Program) (Γ : Bindings) : Reader p :=
  ⟨Read p Γ, fun m => Provides p m Γ, .rfl⟩

theorem Reader.cast (d : Reader p) (w : Width) (ty : i.ty = w.type)
    (inner : d.read e x) (converted : w.image x = z) :
    d.read (.cast i "IntegralCast" e) z := by
  subst z
  exact d.checked.mpr fun m env => w.integralCast ty (d.checked.mp inner m env)

theorem Reader.identity (d : Reader p) (inner : d.read e x) :
    d.read (.cast i "NoOp" e) x :=
  d.checked.mpr fun m env => (d.checked.mp inner m env).cast (by decide) rfl

theorem Reader.truth (d : Reader p)
    (inner : d.read e x) (converted : (if x = 0 then 0 else 1 : Int) = z) :
    d.read (.cast i "IntegralToBoolean" e) z := by
  subst z
  exact d.checked.mpr fun m env => toBool (d.checked.mp inner m env)

inductive Op
  | add
  | sub
  | mul

def Op.symbol : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def Op.eval : Op → Int → Int → Int
  | .add, a, b => a+b
  | .sub, a, b => a-b
  | .mul, a, b => a*b

theorem Reader.binary (d : Reader p) (op : Op) (w : Width)
    (target : i.ty = w.type) (plan : Source.Ordinary p i op.symbol l r)
    (left : d.read l x) (right : d.read r y)
    (range : w.Safe (op.eval x y)) (value : w.result (op.eval x y) = z) :
    d.read (.binary i op.symbol l r) z := by
  subst z
  refine d.checked.mpr fun m env => Eval.binary (d.checked.mp left m env)
    (d.checked.mp right m env) plan.plan plan.flat plan.scalar ?_
  rw [target]
  have reduce : binaryOp m w.type op.symbol (.num x) (.num y) =
      (arithmetic w.type (op.eval x y)).bind (fun v => Except.ok (m,v)) := by
    cases op <;> rfl
  rw [reduce,w.arithmetic_ok range]
  rfl

end Theseus.Framework.Integral
