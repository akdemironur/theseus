import Theseus.Framework.Select
import Lean.Data.Json

/-! Stable structural positions. The path is local to a selected root and
one tree (source, proof or assertion). A position alone grants no permission
to reuse a term, and carries no claim about the result of a lookup. -/
namespace Theseus.Framework

structure Occurrence where
  root : Lean.Name
  path : List Nat
  deriving Inhabited, Repr, DecidableEq, BEq, Hashable

namespace Occurrence

def child (o : Occurrence) (index : Nat) : Occurrence :=
  {o with path := o.path ++ [index]}

theorem child_inj {a b : Occurrence} {i j : Nat} :
    a.child i = b.child j ↔ a = b ∧ i = j := by
  cases a
  cases b
  simp [child, List.append_singleton_inj, and_assoc]

-- Separate numeric name components from arbitrary strings. Dots, slashes,
-- empty components and pretty-printing options cannot change the framing.
private def nameCode : Lean.Name → String
  | .anonymous => ""
  | .str p s => nameCode p ++ "s" ++ toString s.utf8ByteSize ++ ":" ++ s
  | .num p n => nameCode p ++ "n" ++ toString n ++ "."

def render (o : Occurrence) : String :=
  "v1/" ++ nameCode o.root ++ "/" ++ String.intercalate "." (o.path.map toString)

instance : ToString Occurrence := ⟨render⟩

/-- An AST path starts at the selected function body. Indices are zero based.
Optional operands retain their slots even when absent. A handler is reached
by index 1 + its position, after the protected statement at zero. -/
inductive Node where
  | stmt (s : Stmt)
  | expr (e : Expr)

private def exprAt (xs : List Expr) (i : Nat) : Option Node :=
  xs[i]?.map .expr

private def exprChild (e : Expr) (i : Nat) : Option Node :=
  match e with
  | .cast _ _ x | .baseCast _ _ x | .unary _ _ _ x | .placeClass _ _ _ x
  | .deleteObj _ _ x | .member _ x _ | .extended _ x | .cleanup _ x =>
    exprAt [x] i
  | .binary _ _ x y | .arrayAt _ x y => exprAt [x,y] i
  | .cond _ t x y => exprAt [t,x,y] i
  | .call _ _ xs | .specialization _ _ xs | .initList _ xs
  | .aggregate _ _ xs | .construct _ _ xs => exprAt xs i
  | .recordArray _ xs fill => exprAt (xs ++ fill.toList) i
  | .place _ _ x | .raise _ x => exprAt x.toList i
  | .newObj _ count init =>
    match i with
    | 0 => count.map .expr
    | 1 => init.map .expr
    | _ => none
  | .lit .. | .fpLit .. | .isConstant .. | .var .. | .unionRead ..
  | .endInt .. | .endClass .. => none

def Node.edge : Node → Nat → Option Node
  | .expr e, i => exprChild e i
  | .stmt s, i =>
    match s with
    | .seq xs | .block xs => xs[i]?.map .stmt
    | .decl _ x | .arrayDecl _ x | .unionAssign _ _ _ x | .constDecl _ x
    | .fieldInit _ x | .arrayCopy _ _ x _ | .eval x => exprAt [x] i
    | .unionDecl _ _ _ x => exprAt (x.toList.map Prod.snd) i
    | .ret x => exprAt x.toList i
    | .branch t a b | .loop t a b _ => [Node.expr t, .stmt a, .stmt b][i]?
    | .arrayFor _ arr body => [Node.expr arr, .stmt body][i]?
    | .attempt body catches =>
      match i with
      | 0 => some (.stmt body)
      | j+1 => catches[j]?.map (fun p => .stmt p.2)
    | .skip | .uninit .. | .fieldDefault .. | .publish .. | .brk | .cont => none

def Node.atPath (n : Node) : List Nat → Option Node
  | [] => some n
  | i :: more => (n.edge i).bind (fun x => x.atPath more)

theorem Node.append (n : Node) (xs ys : List Nat) :
    n.atPath (xs ++ ys) = (n.atPath xs).bind (fun x => x.atPath ys) := by
  induction xs generalizing n with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append, atPath]
    cases n.edge i with
    | none => rfl
    | some x => exact ih x

/-- Tie a source occurrence to the actual program, overload key, signature,
definition index and selected subtree. The name is the Lean root under
which this use is recorded. Source points are only presentation data. -/
structure At (p : Program) (o : Occurrence) (key : String) (sig : Signature)
    (position : Nat) (node : Node) where
  decl : Definition p
  spelling : decl.key = key
  selected : p.funcs[position]? = some decl.fn
  signature : decl.signature = sig
  resolves : (Node.stmt decl.fn.body).atPath o.path = some node

variable {p : Program} {o : Occurrence} {key : String} {sig : Signature}
  {position : Nat} {n n' : Node}

def At.below (a : At p o key sig position n) {i : Nat} (h : n.edge i = some n') :
    At p (o.child i) key sig position n' where
  decl := a.decl
  spelling := a.spelling
  selected := a.selected
  signature := a.signature
  resolves := by
    simp [child, Node.append, a.resolves, Node.atPath, h]

/-- Literal-prefix linking preserves the index as well as the full body.
A declaration shift needs a different argument. -/
def At.link {q : Program} (a : At p o key sig position n) (l : Header.Linked p q) :
    At q o key sig position n where
  decl := a.decl.link l
  spelling := a.spelling
  selected := by
    have h := a.selected
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp h
    rw [l.funcs] at h
    rw [List.getElem?_take_of_lt valid] at h
    exact h
  signature := (a.decl.signature_link l).trans a.signature
  resolves := a.resolves

theorem At.unique (a : At p o key sig position n) (b : At p o key sig position n') :
    n = n' := by
  have f := Option.some.inj (a.selected.symm.trans b.selected)
  have h := a.resolves
  rw [f, b.resolves] at h
  exact Option.some.inj h.symm

end Occurrence
end Theseus.Framework
