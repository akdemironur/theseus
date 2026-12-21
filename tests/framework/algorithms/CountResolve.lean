import CountSelection
import Theseus.Framework.AlgorithmInvocation

/-! Materialized declaration selection from the call in the public
header. Read operand types and the selected key before importing the
concrete ranges, body witnesses or the client proof. -/
namespace Theseus.Tests.CountExpressions
open Framework CountSelection
abbrev Kind := Library.Search.Scalar
abbrev Mode := Library.Search.Mode

def caller := cpp_select% (select Pair.a_declarations (.free "instances") (some "void ()"))
/-- Statement positions of the call and its two independent local
declarations in the selected caller block. -/
def positions : Kind → Mode → Nat × Nat × Nat
  | .signed, .raw => (10,2,3)
  | .unsigned, .raw => (11,4,5)
  | .signed, .object => (12,6,7)
  | .unsigned, .object => (13,8,9)

def slot (t : Kind) (r : Mode) := (positions t r).1

end Theseus.Tests.CountExpressions

namespace Theseus.Tests.CountCallSelection
open Framework Framework.Algorithm Framework.Algorithm.Count CountExpressions
open Library Logic Logic.Indexed

structure Pick where
  decl : Definition Pair.a
  kind : Kind
  mode : Mode

def fromBody (body : Stmt) (path : List Nat) (signature : Option String := none) : Part.Query Pick := do
  let some (.expr (.specialization _ key [a,b,c])) :=
    (Occurrence.Node.stmt body).atPath path
    | throw ["expected a three-operand specialization"]
  let fn ← select Pair.a_declarations (.free "hit_count") signature (some key)
  let t ← match c.info.ty with
    | .int => pure Search.Scalar.signed
    | .uint => pure Search.Scalar.unsigned
    | _ => throw ["unsupported key type"]
  let r ← match a.info.ty with
    | .ptr _ => pure Search.Mode.raw
    | .record _ => pure Search.Mode.object
    | _ => throw ["unsupported iterator type"]
  unless fn.signature.params == [(a.info.ty,true),(b.info.ty,true),(c.info.ty,false)] do
    throw ["incompatible operand types"]
  return ⟨fn,t,r⟩

def choose (path : List Nat) (signature : Option String := none) : Part.Query Pick :=
  fromBody caller.fn.body path signature

variable (t : Kind) (r : Mode)

theorem decision : choose [slot t r,0] = .ok ⟨CountSelection.selected t r,t,r⟩ := by
  cases t <;> cases r <;> rfl

/-- The independently specified expansion checks the full definition,
including its operand occurrences, iterator operators and record. -/
theorem agreement {x : Pick} (found : choose [slot t r,0] = .ok x) :
    x.kind = t ∧ x.mode = r ∧ x.decl = CountSelection.selected t r ∧
    x.decl.key = (CountSelection.dict t r).name ∧
    Pair.a.funcs[CountSelection.index t r]? = some x.decl.fn ∧
    x.decl.fn = (CountSelection.dict t r).fn ∧
    Accepted Pair.a (CountSelection.dict x.kind x.mode) := by
  cases Except.ok.inj (found.symm.trans (decision t r))
  obtain ⟨name,pos⟩ := CountSelection.exactSelection t r
  have ok := CountSelection.accepted t r
  exact ⟨rfl,rfl,rfl,name,pos,ok.selected _ name,ok⟩

theorem contract (t : Library.Search.Scalar) (r : Library.Search.Mode)
    {p : Program} (link : Header.Linked Pair.a p) :
    Spec p (CountSelection.dict t r) := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := agreement t r (decision t r)
  exact (ok.link link).implementation

#print axioms decision
#print axioms agreement
#print axioms contract

end Theseus.Tests.CountCallSelection
