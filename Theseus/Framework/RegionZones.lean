import Theseus.Framework.Discover

/-! Form a partition of the index range from comparable loop coordinates.
    Branch comparisons give labels for a single, arbitrary old element.
    They are candidates only. The final proof checks every index. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Linear Mutable.Flow

structure Cut where
  form : Form
  text : String
  deriving Inhabited

structure Zone where
  lo : Cut
  hi : Cut
  deriving Inhabited

def Zone.name (z : Zone) : String := "[" ++ z.lo.text ++ ", " ++ z.hi.text ++ ")"

def Zone.bounds (z : Zone) (atIndex : Form) : List Form :=
  [z.lo.form.minus atIndex, (atIndex.minus z.hi.form).offset 1]

def Zone.after (z : Zone) (assignment : List (Option Form)) : Option Zone := do
  let lo ← z.lo.form.subst assignment
  let hi ← z.hi.form.subst assignment
  return ⟨{z.lo with form := lo}, {z.hi with form := hi}⟩

/-- Keep a chain in the partial order supplied by the learned arithmetic.
    Dropping incomparable points yields a coarser partition. -/
def zones (s : Space) (facts : List Form) : Except String (List Zone) := do
  let zero : Cut := ⟨s.lit 0,"0"⟩
  let size : Cut := ⟨s.axis 0,"xs.length"⟩
  let before := fun (a b : Cut) => entails facts (a.form.minus b.form)
  let mut cuts := [zero,size]
  for i in s.activeVars do
    let name := s.ids[i]!
    if i < 2 || s.signed.contains name then continue
    let pt : Cut := ⟨s.axis i, ← s.coordinate name false⟩
    if !before zero pt || !before pt size then continue
    if cuts.any (fun x => before x pt == before pt x) then continue
    let n := (cuts.takeWhile (before · pt)).length
    cuts := cuts.take n ++ [pt] ++ cuts.drop n
  return (cuts.zip (cuts.drop 1)).map fun (a,b) => ⟨a,b⟩

structure Tested where
  index : Form
  label : String
  deriving Inhabited

private def test? (s : Space) (test : Val) (yes : Bool) : Option Tested := do
  let .op op l r := test | none
  let (idx,other,reverse) ← match l,r with
    | .read 0 i,v => some (i,v,false)
    | v,.read 0 i => some (i,v,true)
    | _,_ => none
  let index ← s.affine idx
  let rhs ← s.affine other
  guard ((rhs.coeffs.drop 2).all (· == 0))
  let x ← (s.expression #[] true other).toOption
  let symbol ← match op with
    | "<" | ">" => some op
    | ">=" => some "≥"
    | "<=" => some "≤"
    | "!=" => some "≠"
    | "==" => some "="
    | _ => none
  let cmp := if reverse then x ++ " " ++ symbol ++ " v" else "v " ++ symbol ++ " " ++ x
  return ⟨index,if yes then "(" ++ cmp ++ ")" else "(¬ " ++ cmp ++ ")"⟩

def tests (s : Space) (path : Path) : List Tested :=
  ((s.plan.guard,true) :: path.tests).filterMap fun (v,b) => test? s v b

end Theseus.Framework.Buffer.Discovery.Region
