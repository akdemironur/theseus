import Theseus.Framework.Sites
import Theseus.Library.Mini.ClientSyntax

/-! Read the shared local declarations of a caller. The schema supplies
only abstract field keys. The Entry judgment still checks all expressions,
identities, handlers and source positions in the imported main. -/
namespace Theseus.Applications.MiniInput
open Framework Framework.Part Library.Mini.Caller

structure Declarations where
  plan : String
  vector : String
  lhs : String
  rhs : String
  keep : String
  x : Int
  y : Int

def valueOf (e : Expr) : Query Int :=
  match e with
  | .construct _ _ [.lit _ n,_] => .ok n
  | _ => .error [e.info.atLoc,"expected a tracked source initialized by a literal and a plan"]

def readLocals (ss : List Stmt) : Query Declarations := do
  let plan :: vector :: lhs :: rhs :: _ :: _ :: keep :: _ := ss
    | throw ["expected plan, vector, two tracked locals, two calls and saved pointer"]
  let (p,_) ← binding plan
  let (v,_) ← binding vector
  let (l,x) ← binding lhs
  let (r,y) ← binding rhs
  let (k,_) ← binding keep
  return ⟨p.id,v.id,l.id,r.id,k.id,← valueOf x,← valueOf y⟩

def handler (s : Stmt) : Query String := do
  let .attempt _ [(some param,_)] := s
    | throw [statementSite s,"expected one named exception handler"]
  return param.id

def readFile (decl : Declarations) (first second : String) (schema : File → List Stmt)
    (actual : List Stmt) : Query File := do
  let probe : File := ⟨decl.plan,decl.vector,decl.lhs,decl.rhs,decl.keep,first,second,
    Sites.key,"firstPlan","secondPlan"⟩
  let table ← Sites.collect (schema probe) actual []
  let some x := Sites.find table "firstPlan" | throw ["missing first plan argument"]
  let some y := Sites.find table "secondPlan" | throw ["missing second plan argument"]
  return {probe with pos := Sites.locate table, argX := x, argY := y}

end Theseus.Applications.MiniInput
