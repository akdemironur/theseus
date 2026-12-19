import Theseus.Framework.Select
import Theseus.Logic.LoopSyntax

/-! A callback updates an integer through a reference and returns the
updated value. The count local is consumed by the loop and the parameter
storage is retired at return. Call sites recover the callee and both
arguments from the import. Matches checks the complete function. -/
namespace Theseus.Framework.Counted
open Logic

/-- A mathematical annotation gives the cell value for each remaining
count. The public effect retains exactly its original strength. -/
def Annotated (p : Program) (key : String) (x k z : Int) (_inv : Nat → Int) : Prop :=
  CountEffect p key x k z

def fromBody (p : Program) (key : String) : Except (List String) ManyProof.Source := do
  let d ← definition p key
  let [x,c] := d.fn.params | throw ["expected two parameters in", key]
  let .block [.loop (.binary test _ _ zero)
      (.block [.eval (.call call op [arg]),.eval (.unary dec _ _ count)]) _ _,
      .ret (some ret)] := d.fn.body | throw ["expected a counted callback in",key]
  if direct : isVirtual key = false then
    if plain : x.id ≠ "this" then
      if distinct : x.id ≠ c.id then
        let loc := ManyProof.Locations.mk test.atLoc zero.info.atLoc call.atLoc arg.info.atLoc
          dec.atLoc count.info.atLoc ret.info.atLoc
        return ⟨key,op,x.id,c.id,loc,direct,plain,distinct⟩
  throw ["invalid counted reference parameters in",key]

def fromMain (p : Program) : Except (List String) IntClients.MainSource := do
  let d ← definition p "main"
  let .block [.seq [.decl x (.lit a n)],.seq [.decl c (.lit b k)],
      .seq [.decl y (.call call op [arg,copy])],.ret (some (.binary ret _ _ right))] := d.fn.body
    | throw ["expected two initializers, a reference/count call and a return"]
  if xc : x.id ≠ c.id then
    if xy : x.id ≠ y.id then
      if cy : c.id ≠ y.id then
        let loc := IntClients.MainLocations.mk a.atLoc b.atLoc call.atLoc arg.info.atLoc
          copy.info.atLoc ret.atLoc right.info.atLoc
        return ⟨loc,op,x.id,c.id,y.id,n,k,xc,xy,cy⟩
  throw ["expected distinct local IDs in main"]

variable {p : Program} {key : String} {x k z : Int} {I : Nat → Int}

theorem prove (d : ManyProof.Source) (selected : d.fn = key)
    (full : d.Matches p) (fits : Fits x) (positive : 0 ≤ k) (bounded : k ≤ 2147483647)
    (init : I k.toNat = x) (exit : I 0 = z)
    (step : ∀ r : Nat, (↑(r+1) : Int) ≤ k → CanonicalRefEffect p d.callee (I (r+1)) (I r)) :
    Annotated p key x k z I := by
  subst key
  exact counted_loop_canonical full fits positive bounded I init exit step

theorem advance {y : Int} (op : CanonicalRefEffect p key x y) (same : y = z) :
    CanonicalRefEffect p key x z := same ▸ op

theorem call {Q : Int → Prop} (d : IntClients.MainSource) (full : d.Matches p)
    (op : CountEffect p d.fn d.n d.k z) (nfit : Fits d.n) (kfit : Fits d.k)
    (fits : Fits (z+d.k)) (ret : Q (z+d.k)) :
    VerifiedMain p Q (fun _ => False) :=
  counted_main full nfit kfit op fits ret

/-- A call with no unique contract remains a real proof obligation.
The user can still supply a result witness and a contract explicitly. -/
theorem pending {Q : Int → Prop} (d : IntClients.MainSource) (full : d.Matches p)
    (fn : String) (n k : Int) (key : d.fn = fn) (first : d.n = n) (second : d.k = k)
    (nfit : Fits n) (kfit : Fits k)
    (needs : ∃ z, CountEffect p fn n k z ∧ Fits (z+k) ∧ Q (z+k)) :
    VerifiedMain p Q (fun _ => False) := by
  subst fn n k
  obtain ⟨_,op,fit,ret⟩ := needs
  exact call d full op nfit kfit fit ret

end Theseus.Framework.Counted
