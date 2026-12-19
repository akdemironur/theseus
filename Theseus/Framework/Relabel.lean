import Theseus.Framework.Sites

/-! Instantiate an existing syntax schema with imported labels. The table only
    suggests parameters. Each use must still prove exact lookup of the *whole*
    instantiated definition, including labels, types and all dispatch choices. -/
namespace Theseus.Framework.Sites

variable (f : String → String)
def mark (i : Info) : Info := {i with atLoc := f i.atLoc}

mutual
def remap : Expr → Expr
  | .lit i n => .lit (mark f i) n
  | .fpLit i s => .fpLit (mark f i) s
  | .isConstant i => .isConstant (mark f i)
  | .var i id => .var (mark f i) id
  | .cast i k e => .cast (mark f i) k (remap e)
  | .baseCast i p e => .baseCast (mark f i) p (remap e)
  | .unary i op post e => .unary (mark f i) op post (remap e)
  | .binary i op x y => .binary (mark f i) op (remap x) (remap y)
  | .cond i x y z => .cond (mark f i) (remap x) (remap y) (remap z)
  | .call i k es => .call (mark f i) k (many es)
  | .specialization i k es => .specialization (mark f i) k (many es)
  | .initList i es => .initList (mark f i) (many es)
  | .arrayAt i a j => .arrayAt (mark f i) (remap a) (remap j)
  | .recordArray i es x => .recordArray (mark f i) (many es) (maybe x)
  | .unionRead i r k => .unionRead (mark f i) r k
  | .place i r x => .place (mark f i) r (maybe x)
  | .endInt i r => .endInt (mark f i) r
  | .placeClass i r k e => .placeClass (mark f i) r k (remap e)
  | .endClass i r k => .endClass (mark f i) r k
  | .newObj i n x => .newObj (mark f i) (maybe n) (maybe x)
  | .deleteObj i a e => .deleteObj (mark f i) a (remap e)
  | .member i e k => .member (mark f i) (remap e) k
  | .aggregate i k es => .aggregate (mark f i) k (many es)
  | .construct i k es => .construct (mark f i) k (many es)
  | .extended i e => .extended (mark f i) (remap e)
  | .cleanup i e => .cleanup (mark f i) (remap e)
  | .raise i x => .raise (mark f i) (maybe x)
private def many : List Expr → List Expr
  | [] => []
  | e :: es => remap e :: many es
private def maybe : Option Expr → Option Expr
  | none => none
  | some e => some (remap e)
end

mutual
def remapStmt : Stmt → Stmt
  | .skip => .skip
  | .seq ss => .seq (items ss)
  | .block ss => .block (items ss)
  | .decl p e => .decl p (remap f e)
  | .uninit i p => .uninit (mark f i) p
  | .arrayDecl p e => .arrayDecl p (remap f e)
  | .unionDecl i p fs x => .unionDecl (mark f i) p fs (x.map fun a => (a.1,remap f a.2))
  | .unionAssign i r k e => .unionAssign (mark f i) r k (remap f e)
  | .constDecl p e => .constDecl p (remap f e)
  | .fieldInit p e => .fieldInit p (remap f e)
  | .fieldDefault i p => .fieldDefault (mark f i) p
  | .arrayCopy i p e k => .arrayCopy (mark f i) p (remap f e) k
  | .eval e => .eval (remap f e)
  | .ret x => .ret (x.map (remap f))
  | .branch e l r => .branch (remap f e) (remapStmt l) (remapStmt r)
  | .loop e s t a => .loop (remap f e) (remapStmt s) (remapStmt t) a
  | .arrayFor p e s => .arrayFor p (remap f e) (remapStmt s)
  | .publish i x y z a b => .publish (mark f i) x y z a b
  | .brk => .brk
  | .cont => .cont
  | .attempt s hs => .attempt (remapStmt s) (casesOf hs)
private def items : List Stmt → List Stmt
  | [] => []
  | s :: ss => remapStmt s :: items ss
private def casesOf : List (Option Param × Stmt) → List (Option Param × Stmt)
  | [] => []
  | x :: xs => handler x :: casesOf xs
private def handler : Option Param × Stmt → Option Param × Stmt
  | (p,s) => (p,remapStmt s)
end

def function (d : Func) : Func := {d with body := remapStmt f d.body}

end Theseus.Framework.Sites
