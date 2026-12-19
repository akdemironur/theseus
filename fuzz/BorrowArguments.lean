import Theseus.Framework.Projection
import Theseus.Library.RefArray.NumberLifetime
import Theseus.Library.RefArray.ObjectLifetime

/-! Recover the positions and alias pattern of the four frozen template
instances. Both open proofs require equality with the entire main body.
The selector does no execution and never sees the requested result. -/
namespace Projected
open Theseus Framework Framework.Part Library RefArray RefArray.Caller

structure Args where
  selected : Selection
  file : File
  locs : Objects.Locations
  x : Int
  y : Int
  middle : List Bool

def value (s : Stmt) : Query (String × Int × String × String × String) := do
  let (p,e) ← binding s
  match e with
  | .lit i x => return (p.id,x,i.atLoc,"","")
  | .construct c _ [.lit i x,.var a _] => return (p.id,x,i.atLoc,c.atLoc,a.atLoc)
  | _ => throw [e.info.atLoc,"expected an integer or a tracked element"]

def callSite (s : Stmt) : Query Call := do
  let .specialization i _ [.var j _] ← expression s
    | throw [statementSite s,"expected a unary specialization"]
  return ⟨i.atLoc,j.atLoc⟩

def aliasOf (a b : String) (e : Expr) : Query Bool := do
  let .unary _ "&" _ (.var i id) := e | throw [e.info.atLoc,"expected an address"]
  if id == a then return false
  if id == b then return true
  throw [i.atLoc,"address does not refer to either element"]

def lastRead (s : Stmt) : Query (String × String × Nat) := do
  let e ← operand (← expression s) 0
  let e := match e with | .member _ inner _ => inner | other => other
  let .call i _ [_,.lit l n] := e | throw [e.info.atLoc,"expected an indexed access"]
  if n < 0 then throw [l.atLoc,"negative index"]
  return (i.atLoc,l.atLoc,n.toNat)

def arguments (p : Program) : Query Args := do
  let body ← block (← definition p "main").fn.body
  let (planId,planPos,ss) ← match body with
    | .seq [.decl d (.construct i _ [])] :: rest => pure (d.id,i.atLoc,rest)
    | _ => pure ("","",body)
  let x :: y :: arr :: init :: tail := ss | throw ["expected a borrowed array"]
  let (a,m,litA,ctorA,refA) ← value x
  let (b,n,litB,ctorB,refB) ← value y
  let .seq [.arrayDecl data (.initList i items)] := arr
    | throw [statementSite arr,"expected an initialized pointer array"]
  let selected ← match planId.isEmpty,items.length with
    | true,2 => pure Selection.int2
    | true,4 => pure Selection.int4
    | false,2 => pure Selection.tracked2
    | false,4 => pure Selection.tracked4
    | _,_ => throw [i.atLoc,"capacity does not match a selected template"]
  let mid := (← items.mapM (aliasOf a b)).drop 1 |>.dropLast
  let outer := items.map (fun e => e.info.atLoc)
  let inner ← items.mapM (fun e => do return (← operand e 0).info.atLoc)
  let (o,e) ← binding init
  let ret :: calls := tail.reverse | throw ["missing final read"]
  let (readSite,atIndex,j) ← lastRead ret
  let g : File := ⟨a,b,data.id,o.id,litA,litB,i.atLoc,fun k => outer[k]?.getD "",
    fun k => inner[k]?.getD "",e.info.atLoc,(← operand e 0).info.atLoc,
    ⟨← calls.reverse.mapM callSite,readSite,atIndex,j⟩⟩
  return ⟨selected,g,⟨planId,planPos,ctorA,ctorB,refA,refB⟩,m,n,mid⟩

def Args.choice (q : Args) :=
  (swapped q.file.tail.calls false q.middle true)[q.file.tail.j]?.getD false

end Projected
