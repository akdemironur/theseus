import Theseus.Framework.Sites
import Theseus.Library.Dynamic.Client

/-! Charged adapter for the frozen dynamic array grammar. It infers the
three slices and source locations. Verification also requires the full
entry equality, binding distinctness, signed bounds and a valid read. -/
namespace Projected
open Theseus Framework Framework.Part Library Library.Dynamic.Client Logic

structure Args where
  layout : Layout
  fn : String
  left : List Int
  middle : List Int
  right : List Int
  index : Nat

def literal (e : Expr) : Query Int :=
  match e with
  | .lit _ x => .ok x
  | _ => .error [e.info.atLoc,"expected a literal"]

def quantity (e : Expr) : Query Nat := do
  let x ← literal e
  if x < 0 then throw [e.info.atLoc,"expected nonnegative index or count"]
  return x.toNat

def item (i : Nat) := "element " ++ toString i

def arguments (p : Program) : Query Args := do
  let ss ← block (← definition p "main").fn.body
  let [init,call,save,_,_] := ss | throw ["expected allocation, call, read, deletion and return"]
  let (data,.newObj _ _ (some (.initList _ values))) ← binding init
    | throw [statementSite init,"expected initialized dynamic array"]
  let xs ← values.mapM literal
  let .call site fn [ptr,count] ← expression call
    | throw [statementSite call,"expected a range call"]
  let i ← quantity (← operand ptr 1)
  let n ← quantity count
  if i + n > xs.length then throw [site.atLoc,"range extends past the allocation"]
  let (saved,read) ← binding save
  let j ← quantity (← descend read [0,1])
  if j >= xs.length then throw [read.info.atLoc,"read outside the allocated array"]
  let d : Layout := ⟨data.id,saved.id,Sites.key,item⟩
  let t ← Sites.collect (d.statements fn xs i n j) ss []
  return ⟨⟨data.id,saved.id,Sites.locate t,fun k => (Sites.find t (item k)).getD ""⟩,
    fn,xs.take i,(xs.drop i).take n,xs.drop (i+n),j⟩

theorem useSlice {p : Program} {z : Int} (a : Args)
    (spec : Reverse.Spec p a.fn)
    (entry : Entry p a.layout a.fn (a.left ++ a.middle ++ a.right)
      a.left.length a.middle.length a.index)
    (distinct : a.layout.dataId ≠ a.layout.answerId)
    (fits : ∀ x ∈ a.left ++ a.middle ++ a.right, Fits x)
    (bound : (a.left ++ a.middle ++ a.right).length ≤ 2147483647)
    (read : (a.left ++ a.middle.reverse ++ a.right)[a.index]? = some z) :
    VerifiedMain p (· = z) (fun _ => False) :=
  verify (left := a.left) (xs := a.middle) (right := a.right)
    entry distinct fits bound read spec

end Projected
