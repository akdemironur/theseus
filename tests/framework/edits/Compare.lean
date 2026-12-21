import A
import B
import EditA
import EditB
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode

/-! Compare the imported examples including their source labels. These equalities
pin the unchanged terms and delimit what still needs semantic reproof. -/
namespace Pair.Edits
open Theseus Theseus.Framework

def oldCount := cpp_select% (select a_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))
def newCount := cpp_select% (select editA_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))
def oldReset := cpp_select% (select b_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def newReset := cpp_select% (select editB_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def getA := cpp_select% (select editA_declarations (.method "Accumulator" "get")
  (some "int () const noexcept"))
def getB := cpp_select% (select editB_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def dropB := cpp_select% (select editB_declarations (.destructor "OwnerCell")
  (some "void () noexcept"))

def node (f : Func) := (Occurrence.Node.stmt f.body).atPath

def decision : Occurrence.At editA ⟨``Pair.editA,[1,1,0,0]⟩ oldCount.key oldCount.signature 9
    ((node oldCount.fn [1,1,0,0]).get (by rfl)) := ⟨newCount,rfl,rfl,rfl,rfl⟩

def nullArm : Occurrence.At editB ⟨``Pair.editB,[0,0,1]⟩ oldReset.key oldReset.signature 4
    ((node oldReset.fn [0,0,1]).get (by rfl)) := ⟨newReset,rfl,rfl,rfl,rfl⟩

theorem bindings :
    editA_declarations.files = a_declarations.files ∧
    editB_declarations.files = b_declarations.files ∧
    a.funcs[9]? = some oldCount.fn ∧ b.funcs[4]? = some oldReset.fn ∧
    node newCount.fn [1,1,0,2] = some (.stmt .skip) ∧
    node newCount.fn [1,2] = some (.stmt .skip) ∧
    node newReset.fn [0,0,2] = some (.stmt .skip) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem retained :
    a.funcs[2]? = some getA.fn ∧ editA.funcs[2]? = some getA.fn ∧
    b.funcs[2]? = some getB.fn ∧ editB.funcs[2]? = some getB.fn ∧
    b.funcs[1]? = some dropB.fn ∧ editB.funcs[1]? = some dropB.fn ∧
    node oldCount.fn [1,0] = node newCount.fn [1,0] ∧
    node oldCount.fn [1,1,0,0,0] = node newCount.fn [1,1,0,0,0] ∧
    node oldCount.fn [1,1,1,0] = node newCount.fn [1,1,1,0] ∧
    node oldCount.fn [2,0] = node newCount.fn [2,0] ∧
    node oldReset.fn [0,0] = node newReset.fn [0,0] ∧
    ∃ init, node newReset.fn [0,0,1,0,0] = some
      (.stmt (.decl ⟨"d4",.record "OwnerCell",false⟩ init)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,rfl⟩

def countLoc (col : String) (cat : Cat) : Info :=
  ⟨.int,cat,"examples/deterministic/count.hpp:22:" ++ col⟩

def oldHit (id : String) : Expr :=
  .unary (countLoc "21" .lvalue) "++" false (.var (countLoc "23" .lvalue) id)

def newHit (id : String) : Expr :=
  .binary (countLoc "21" .lvalue) "=" (.var (countLoc "21" .lvalue) id)
    (.binary (countLoc "28" .prvalue) "+"
      (.cast (countLoc "28" .prvalue) "LValueToRValue" (.var (countLoc "28" .lvalue) id))
      (.lit (countLoc "35" .prvalue) 1))

def withHit (f : Func) (hit : Expr) : Func :=
  match f.body with
  | .block [init,.loop guard (.block [.branch test _ .skip,step]) .skip true,ret] =>
    {f with body := .block [init,.loop guard
      (.block [.branch test (.block [.eval hit]) .skip,step]) .skip true,ret]}
  | _ => f

/-- Check the entire loop for each materialized overload. Only the true arm changes. -/
structure HitChange (i : Nat) (id : String) : Prop where
  oldSite : a.funcs[i]?.bind (node · [1,1,0,1,0,0]) = some (.expr (oldHit id))
  oldBody : a.funcs[i]? = a.funcs[i]?.map (withHit · (oldHit id))
  newBody : editA.funcs[i]? = a.funcs[i]?.map (withHit · (newHit id))
  newSite : editA.funcs[i]?.bind (node · [1,1,0,1,0,0]) = some (.expr (newHit id))

theorem exactA :
    editA = {a with funcs := editA.funcs} ∧
    editA.funcs.take 9 = a.funcs.take 9 ∧ editA.funcs.drop 13 = a.funcs.drop 13 ∧
    HitChange 9 "d9" ∧ HitChange 10 "d13" ∧ HitChange 11 "d17" ∧ HitChange 12 "d21" :=
  ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

def loc (pos : String) (ty : Ty) (cat : Cat) : Info :=
  ⟨ty,cat,"examples/deterministic/b/owner.hpp:" ++ pos⟩

def load (pos : String) (ty : Ty) (arg : Expr) : Expr :=
  .cast (loc pos ty .prvalue) "LValueToRValue" arg

def ptr (pos : String) : Expr :=
  let owner := Ty.record "OwnerCell"
  .member (loc pos (.ptr .int) .lvalue)
    (.unary (loc pos owner .lvalue) "*" false
      (load pos (.ptr owner) (.var (loc pos (.ptr owner) .lvalue) "this"))) "d1"

def assign (line : String) : Stmt :=
  let pos := line ++ ":11"
  .eval (.binary (loc (line ++ ":5") (.ptr .int) .lvalue) "=" (ptr (line ++ ":5"))
    (load pos (.ptr .int) (.var (loc pos (.ptr .int) .lvalue) "d3")))

def oldSuffix : List Stmt :=
  [.eval (.deleteObj (loc "30:5" .void .prvalue) false (load "30:12" (.ptr .int) (ptr "30:12"))),
   assign "31"]

def newSuffix : List Stmt :=
  [.seq [.decl ⟨"d5",.ptr .int,false⟩ (load "30:20" (.ptr .int) (ptr "30:20"))],
   .eval (.deleteObj (loc "31:5" .void .prvalue) false
    (load "31:12" (.ptr .int) (.var (loc "31:12" (.ptr .int) .lvalue) "d5"))),
   assign "32"]

def withSuffix (suffix : List Stmt) : Func :=
  match oldReset.fn.body with
  | .seq [.block (.branch test yes .skip :: _)] =>
    {oldReset.fn with body := .seq [.block (.branch test yes .skip :: suffix)]}
  | _ => oldReset.fn

theorem exactB :
    oldReset.fn = withSuffix oldSuffix ∧ newReset.fn = withSuffix newSuffix ∧
    editB = {b with funcs := b.funcs.take 4 ++ [newReset.fn]} ∧
    b.funcs.length = 5 ∧
    node newReset.fn [0,1,0] = some (.stmt
      (.decl ⟨"d5",.ptr .int,false⟩ (load "30:20" (.ptr .int) (ptr "30:20")))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem changed :
    oldCount.fn.body ≠ newCount.fn.body ∧ oldReset.fn.body ≠ newReset.fn.body := by
  constructor
  · intro h
    have bad := congrArg (fun s => (Occurrence.Node.stmt s).atPath [1,1,0,1,0,0]) h
    change some (Occurrence.Node.expr (oldHit "d9")) = some (.expr (newHit "d9")) at bad
    cases bad
  · intro h
    have bad := congrArg (fun s => (Occurrence.Node.stmt s).atPath [0,1,0]) h
    change some (Occurrence.Node.expr _) = some (.stmt _) at bad
    cases bad

#print axioms decision
#print axioms nullArm
#print axioms bindings
#print axioms retained
#print axioms exactA
#print axioms exactB
#print axioms changed
end Pair.Edits
