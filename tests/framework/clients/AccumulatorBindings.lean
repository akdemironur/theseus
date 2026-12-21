import AccumulatorClient
import Theseus.Framework.SelectionMode
import Theseus.Framework.Occurrence
import A
import Alternative
import ClientStepA
import ClientStepAlternative
import ClientRefuseA
import ClientRefuseAlternative

/-! Native source link. Only this module needs the generated programs.
    All four clients use the same separately checked open derivations.
    Constructor, cleanup and method implementations remain explicit inputs. -/
namespace Accumulator.Client.Native
open Theseus Theseus.Framework Theseus.Logic

variable {p h : Program}

/-- Extract locations, local names and early returns from the selected
    caller. The candidate alone is insufficient. Checked.body requires
    exact agreement, including calls, literals, casts and value categories. -/
def test? : Stmt → Option Check
  | .branch (.unary i "!" false (.call j _ _)) reject .skip =>
    some ⟨true,i.atLoc,j.atLoc,reject⟩
  | .branch (.call i _ _) reject .skip => some ⟨false,i.atLoc,i.atLoc,reject⟩
  | _ => none

def plan? (stmt : Stmt) : Option Plan := do
  let .block (.seq [.decl x (.construct c _ [.lit l z])] :: rest) := stmt | none
  let .ret (some (.call final _ _)) :: tests := rest.reverse | none
  return ⟨x.id,c.atLoc,l.atLoc,z,← tests.reverse.mapM test?,final.atLoc⟩

structure Source (p : Program) where
  main : Definition p
  ctor : Definition p
  advance : Definition p
  get : Definition p
  plan : Plan

def query (labels : Declarations p) : Except (List String) (Source p) := do
  let main ← definition p "main"
  let ctor ← select labels (.constructor "Accumulator") (some "void (int) noexcept")
  let advance ← select labels (.method "Accumulator" "advance") (some "bool () noexcept")
  let get ← select labels (.method "Accumulator" "get") (some "int () const noexcept")
  let some plan := plan? main.fn.body | throw ["expected a local, tests and an observer return"]
  return ⟨main,ctor,advance,get,plan⟩

def Source.names (d : Source p) : Names := ⟨d.ctor.key,d.advance.key,d.get.key⟩

structure Checked (h : Program) {p : Program} (d : Source p) : Prop where
  link : Header.Linked h p
  position : p.funcs[14]? = some d.main.fn
  ctorAt : p.funcs[0]? = some d.ctor.fn
  advanceAt : p.funcs[1]? = some d.advance.fn
  getAt : p.funcs[2]? = some d.get.fn
  key : d.main.key = "main"
  main : d.main.signature = ⟨[],.int,false,false⟩
  ctor : d.ctor.signature = ⟨[(.ptr ty,false),(.int,false)],.void,true,false⟩
  advance : d.advance.signature = ⟨[(.ptr ty,false)],.bool,true,false⟩
  get : d.get.signature = ⟨[(.ptr ty,false)],.int,true,false⟩
  body : d.main.fn.body = d.plan.main d.names

variable {d : Source p}

def Checked.root (c : Checked h d) (name : Lean.Name) :
    Occurrence.At p ⟨name,[]⟩ "main" ⟨[],.int,false,false⟩ 14 (.stmt (d.plan.main d.names)) :=
  ⟨d.main,c.key,c.position,c.main,by rw [c.body]; rfl⟩

theorem Checked.entry (c : Checked h d) : Entry p d.names d.plan := by
  have found := d.main.found
  rw [c.key] at found
  unfold Entry initial
  rw [found,c.link.noModule]
  simp only [c.body]
  rfl

def stepA := cpp_select% (query Pair.clientStepA_declarations)
def stepAlternative := cpp_select% (query Pair.clientStepAlternative_declarations)
def refuseA := cpp_select% (query Pair.clientRefuseA_declarations)
def refuseAlternative := cpp_select% (query Pair.clientRefuseAlternative_declarations)

theorem stepA_checked : Checked Pair.a stepA := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

theorem stepAlternative_checked : Checked Pair.alternative stepAlternative := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

theorem refuseA_checked : Checked Pair.a refuseA := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

theorem refuseAlternative_checked : Checked Pair.alternative refuseAlternative := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

def stepARoot := stepA_checked.root ``Pair.clientStepA
def stepAlternativeRoot := stepAlternative_checked.root ``Pair.clientStepAlternative
def refuseARoot := refuseA_checked.root ``Pair.clientRefuseA
def refuseAlternativeRoot := refuseAlternative_checked.root ``Pair.clientRefuseAlternative

/-- The selected method keys agree, but the caller's local declaration
    moved. Swapping headers or copying the old caller body is invalid. -/
theorem replacement :
    stepA.names = stepAlternative.names ∧ refuseA.names = refuseAlternative.names ∧
    stepA.plan.id ≠ stepAlternative.plan.id ∧ refuseA.plan.id ≠ refuseAlternative.plan.id ∧
    ¬ Header.Linked Pair.a Pair.clientStepAlternative ∧
    ¬ Header.Linked Pair.alternative Pair.clientRefuseA := by
  refine ⟨rfl,rfl,by decide,by decide,?_,?_⟩
  · intro swap
    have bad : some 1 = some 2 :=
      congrArg (fun rs => rs.head?.map (fun r => r.fields.length)) swap.records
    contradiction
  · intro swap
    have bad : some 2 = some 1 :=
      congrArg (fun rs => rs.head?.map (fun r => r.fields.length)) swap.records
    contradiction

def ClientAt (d : Source p) (z : Int) (calls : Nat) : Prop :=
  ∀ {S : Type} {V : View S} {cost : Nat}, Spec p d.advance.key d.get.key V →
    Lifetime p d.names V d.plan cost → 1 + cost + calls ≤ 2^31 →
    Complete p z (1 + cost + calls)

theorem clientStepA : ClientAt stepA 4 2 :=
  fun ops life room => step stepA_checked.entry rfl rfl ops life room

theorem clientStepAlternative : ClientAt stepAlternative 4 2 :=
  fun ops life room => step stepAlternative_checked.entry rfl rfl ops life room

theorem clientRefuseA : ClientAt refuseA 10 3 :=
  fun ops life room => refuse refuseA_checked.entry rfl rfl ops life room

theorem clientRefuseAlternative : ClientAt refuseAlternative 10 3 :=
  fun ops life room => refuse refuseAlternative_checked.entry rfl rfl ops life room

theorem ClientAt.verified {z : Int} {calls : Nat} {S : Type} {V : View S} {cost : Nat}
    (client : ClientAt d z calls) (ops : Spec p d.advance.key d.get.key V)
    (life : Lifetime p d.names V d.plan cost) (room : 1 + cost + calls ≤ 2^31) :
    VerifiedMain p (· = z) (fun _ => False) :=
  (client ops life room).verified

#print axioms stepARoot
#print axioms stepAlternativeRoot
#print axioms refuseARoot
#print axioms refuseAlternativeRoot
#print axioms replacement
#print axioms clientStepA
#print axioms clientStepAlternative
#print axioms clientRefuseA
#print axioms clientRefuseAlternative
#print axioms ClientAt.verified
end Accumulator.Client.Native
