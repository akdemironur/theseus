import Theseus.Framework.Client
import Theseus.Framework.Projection
import Theseus.Framework.ResultGuard

/-! A client using a literal array and a record, optionally probing a
callee before a final call. Source extraction supplies untrusted inputs.
A registered law still has to prove the actual entry, precondition and
requested answer for the exact same program and dictionary. -/
namespace Theseus.Framework.Aggregate
open Logic Part

structure Literal where
  info : Info
  value : Int

structure Local where
  param : Param
  start : String
  items : List Literal

structure Use where
  key : String
  site : String
  first : String
  second : String

structure Source where
  array : Local
  record : Local
  probe : Option (ResultGuard × Use)
  conversion : String
  last : Use

def readLiteral (e : Expr) : Query Literal := do
  let .lit i n := e | throw [e.info.atLoc,"expected an integral literal"]
  return ⟨i,n⟩

def readUse (e : Expr) : Query Use :=
  match e with
  | .specialization i name [a,b] | .call i name [a,b] =>
      .ok ⟨name,i.atLoc,a.info.atLoc,b.info.atLoc⟩
  | _ => .error [e.info.atLoc,"expected a two-argument call"]

def readProbe (s : Stmt) : Query (ResultGuard × Use) := do
  let .branch (.cast i "IntegralToBoolean" call) (.block [.ret (some v)]) .skip := s
    | throw [statementSite s,"expected a guarded return"]
  let lit ← readLiteral v
  return (⟨i.atLoc,lit.info.atLoc,lit.value⟩,← readUse call)

def parse (p : Program) : Query Source := do
  let ss ← block (← definition p "main").fn.body
  let .seq [.arrayDecl arr (.initList ai xs)] :: recDecl :: tail := ss
    | throw ["expected a local array followed by a record"]
  let (r,.aggregate ri .braces ys) ← binding recDecl
    | throw [statementSite recDecl,"expected a braced record"]
  let (first,last) ← match tail with
    | [finish] => pure (none,finish)
    | [test,finish] => do pure (some (← readProbe test),finish)
    | _ => throw ["expected a final return with at most one preceding test"]
  let .ret (some (.cast result "NoOp" (.cast _ "IntegralCast" callee))) := last
    | throw [statementSite last,"expected a converted call result"]
  return ⟨⟨arr,ai.atLoc,← xs.mapM readLiteral⟩,⟨r,ri.atLoc,← ys.mapM readLiteral⟩,
    first,result.atLoc,← readUse callee⟩

/-- A dictionary interpretation is a proof obligation. The parser has no
access to the requested answer or to the implementation. -/
class Interface {ι : Type} (C : Program → ι → Prop) where
  Arguments : Type
  interpret : Source → Query Arguments
  index : Arguments → ι
  accepts : Arguments → Bool
  answer : Arguments → Int
  Entry : Program → Arguments → Prop
  verify : ∀ {p a}, Entry p a → accepts a = true → C p (index a) →
    VerifiedMain p (· = answer a) (fun _ => False)

variable {ι : Type} {p : Program} {i : ι} {C : Program → ι → Prop} [api : Interface C]

def arguments (S : Program → ι → Prop) [law : Interface S] (program : Program) :
    Query law.Arguments := parse program >>= law.interpret

def applicable (_ : C p i) (a : api.Arguments) := api.index a = i

theorem close {z : Int} (contract : C p i) (a : api.Arguments)
    (key : api.index a = i) (entry : api.Entry p a) (pre : api.accepts a = true)
    (answer : api.answer a = z) : VerifiedMain p (· = z) (fun _ => False) := by
  subst z i
  exact api.verify entry pre contract

end Theseus.Framework.Aggregate
