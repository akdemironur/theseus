import Theseus.Framework.Projection

/-! Relabel an existing syntax schema with the sites of the imported tree.
The traversal supplies arguments only. The caller still proves equality
with the *entire* selected definition before using its semantics. -/
namespace Theseus.Framework.Sites
open Part

mutual
def expression (e : Expr) : List String :=
  e.info.atLoc :: match e with
  | .cast _ _ a | .baseCast _ _ a | .unary _ _ _ a | .placeClass _ _ _ a
  | .deleteObj _ _ a | .member _ a _ | .extended _ a | .cleanup _ a => expression a
  | .binary _ _ a b | .arrayAt _ a b => expression a ++ expression b
  | .cond _ a b c => expression a ++ expression b ++ expression c
  | .call _ _ xs | .specialization _ _ xs | .initList _ xs
  | .aggregate _ _ xs | .construct _ _ xs => expressions xs
  | .recordArray _ xs fill => expressions xs ++ (optional fill)
  | .place _ _ init | .raise _ init => (optional init)
  | .newObj _ n init => (optional n) ++ (optional init)
  | .lit .. | .fpLit .. | .isConstant .. | .var .. | .unionRead ..
  | .endInt .. | .endClass .. => []

private def expressions : List Expr → List String
  | [] => []
  | e :: es => expression e ++ expressions es

private def optional : Option Expr → List String
  | none => []
  | some e => expression e
end

mutual
def statement : Stmt → List String
  | .skip | .brk | .cont => []
  | .block ss | .seq ss => statements ss
  | .decl _ e | .arrayDecl _ e | .constDecl _ e | .fieldInit _ e | .eval e => expression e
  | .uninit i _ | .fieldDefault i _ | .publish i .. => [i.atLoc]
  | .unionDecl i _ _ init => i.atLoc :: (init.map fun t => expression t.2).getD []
  | .unionAssign i _ _ e | .arrayCopy i _ e _ => i.atLoc :: expression e
  | .ret e => (e.map expression).getD []
  | .branch e a b | .loop e a b _ => expression e ++ statement a ++ statement b
  | .arrayFor _ e body => expression e ++ statement body
  | .attempt body handlers => statement body ++ arms handlers

private def statements : List Stmt → List String
  | [] => []
  | s :: ss => statement s ++ statements ss

private def arms : List (Option Param × Stmt) → List String
  | [] => []
  | x :: xs => arm x ++ arms xs

private def arm : Option Param × Stmt → List String
  | (_,s) => statement s
end

abbrev Table := List (String × String)

def find (t : Table) (key : String) : Option String :=
  (t.find? fun entry => entry.1 == key).map Prod.snd

def associate (t : Table) : List String → List String → Query Table
  | [], [] => .ok t
  | [], site::_ => .error [site,"unexpected expression in imported statement"]
  | key::_, [] => .error ["missing expression for schema field",key]
  | key::keys, site::sites =>
      match find t key with
      | none => associate ((key,site)::t) keys sites
      | some prior =>
        if site == prior then associate t keys sites
        else .error [site,"conflicting source locations for",key,"previously",prior]

def collect : List Stmt → List Stmt → Table → Query Table
  | [], [], t => .ok t
  | [], s::_, _ => .error [statementSite s,"unexpected statement"]
  | _::_, [], _ => .error ["missing imported statement"]
  | expected::rest, actual::tail, t => do
      collect rest tail (← associate t (statement expected) (statement actual))

/-- The two numbers are abstract field keys from the existing schema.
No decoding of a physical file position is involved. -/
def key (i j : Nat) : String := toString i ++ "/" ++ toString j

def locate (t : Table) (i j : Nat) := (find t (key i j)).getD ""

end Theseus.Framework.Sites
