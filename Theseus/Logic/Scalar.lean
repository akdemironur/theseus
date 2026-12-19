import Theseus.Logic.ProofMode
import Theseus.Logic.ReturnRules
import Theseus.Logic.RefParam
import Theseus.Logic.ManyRules

/-! Open rules for read-only expressions. A context specifies which
variable names the proof is entitled to read and what they contain.
The actual lookup, load and *both* operator orders have to agree. -/
namespace Theseus.Logic.Source

abbrev Context := String → Int → Prop
def Access (m : Memory) : Context := fun x z =>
  ∃ a, m.lookup x = .ok (.loc a) ∧ m.load (.loc a) = .ok (.num z)

def Reads (p : Program) (Γ : Context) (e : Expr) (z : Int) : Prop :=
  ∀ m, (∀ x n, Γ x n → Access m x n) → Eval p e m (.num z) m

def single (id : String) (n : Int) : Context := fun x v => x = id ∧ v = n

def Test (p : Program) (Γ : Context) (e : Expr) (P : Prop) : Prop :=
  ∀ (m : Memory), (∀ x n, Γ x n → Access m x n) →
    ∀ d : Decidable P, Eval p e m (boolean (@decide P d)) m

variable {p : Program} {Γ : Context} {i j : Info} {x y z n : Int} {l r : Expr}
  {id : String} {m : Memory} {b : Block} {a : Addr} {op : String}

theorem Reads.lit (val : literal i n = .num n) : Reads p Γ (.lit i n) n := by
  intro m _
  rw [← val]
  exact Eval.lit

theorem Reads.var (get : Γ id n) :
    Reads p Γ (.cast i "LValueToRValue" (.var j id)) n := by
  intro m valid
  obtain ⟨a,lookup,load⟩ := valid id n get
  exact Eval.cast (Eval.var lookup) (by decide) load

theorem Reads.param :
    Reads p (single id n) (.cast i "LValueToRValue" (.var j id)) n :=
  Reads.var ⟨rfl,rfl⟩

theorem Reads.localInt (lookup : m.lookup id = .ok (.loc a))
    (load : m.load (.loc a) = .ok (.num n)) :
    Reads p (Access m) (.cast i "LValueToRValue" (.var j id)) n :=
  Reads.var ⟨a,lookup,load⟩

structure Ordinary (p : Program) (i : Info) (op : String) (l r : Expr) : Prop where
  plan : binaryCode i op l r = [.eval l,.eval r,.binary i op false]
  flat : callTree? (.binary i op l r) = none
  scalar : Scalar.region? p i op l r = none

theorem Reads.checked
    (plan : Ordinary p i op l r) (left : Reads p Γ l x) (right : Reads p Γ r y)
    (compute : ∀ m, binaryOp m i.ty op (.num x) (.num y) = .ok (m,.num z)) :
    Reads p Γ (.binary i op l r) z :=
  fun m h => Eval.binary (left m h) (right m h) plan.plan plan.flat plan.scalar (compute m)

theorem Reads.add (ty : i.ty = .int) (plan : Ordinary p i "+" l r)
    (left : Reads p Γ l x) (right : Reads p Γ r y) (bounds : Fits (x+y)) :
    Reads p Γ (.binary i "+" l r) (x+y) := by
  refine checked plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x+y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bounds]
  rfl

theorem Reads.sub (ty : i.ty = .int) (plan : Ordinary p i "-" l r)
    (left : Reads p Γ l x) (right : Reads p Γ r y) (bounds : Fits (x-y)) :
    Reads p Γ (.binary i "-" l r) (x-y) := by
  refine checked plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x-y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bounds]
  rfl

theorem Reads.mul (ty : i.ty = .int) (plan : Ordinary p i "*" l r)
    (left : Reads p Γ l x) (right : Reads p Γ r y) (bounds : Fits (x*y)) :
    Reads p Γ (.binary i "*" l r) (x*y) := by
  refine checked plan left right ?_
  intro m
  rw [ty]
  change (arithmetic .int (x*y)).bind (fun v => Except.ok (m,v)) = _
  rw [arithmetic_int bounds]
  rfl

theorem Test.compare {P : Prop} [inst : Decidable P]
    (plan : Ordinary p i op l r) (left : Reads p Γ l x) (right : Reads p Γ r y)
    (compute : ∀ m, binaryOp m i.ty op (.num x) (.num y) = .ok (m,boolean (decide P))) :
    Test p Γ (.binary i op l r) P := by
  intro m h d
  rw [Subsingleton.elim d inst]
  unfold boolean at *
  exact Eval.binary (left m h) (right m h) plan.plan plan.flat plan.scalar (compute m)

theorem Test.lt (plan : Ordinary p i "<" l r) (left : Reads p Γ l x) (right : Reads p Γ r y) :
    Test p Γ (.binary i "<" l r) (x < y) :=
  Test.compare plan left right (fun _ => rfl)

theorem Test.gt (plan : Ordinary p i ">" l r) (left : Reads p Γ l x) (right : Reads p Γ r y) :
    Test p Γ (.binary i ">" l r) (x > y) :=
  Test.compare plan left right (fun _ => rfl)

theorem Test.le (plan : Ordinary p i "<=" l r) (left : Reads p Γ l x) (right : Reads p Γ r y) :
    Test p Γ (.binary i "<=" l r) (x ≤ y) :=
  Test.compare plan left right (fun _ => rfl)

theorem Test.ge (plan : Ordinary p i ">=" l r) (left : Reads p Γ l x) (right : Reads p Γ r y) :
    Test p Γ (.binary i ">=" l r) (x ≥ y) :=
  Test.compare plan left right (fun _ => rfl)

end Theseus.Logic.Source
