import Theseus.Library.Ring.Fold
import Theseus.Applications.CircularFill

/-! Signed product under both evaluation orders. The selected iterator
    element is checked against the abstract sequence and the loan is
    returned before the accumulator update. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (var)
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

structure Scan where
  u : String
  o : String
  w : String
  z : String
  it : String
  beginPos : String
  left : String
  testOp : String
  right : String
  stepOp : String
  stepArg : String
  dest : String
  factor : String
  star : String
  elem : String
  inc : String
  incArg : String

structure Scan.OK (f : Scan) : Prop where
  ring : f.o ≠ f.it
  factor : f.w ≠ f.it
  total : f.z ≠ f.it

def accumulate (f : Scan) (dest weight op atVar : String) : Stmt :=
  let left := Expr.cast ⟨.int,.prvalue,weight⟩ "LValueToRValue" (var weight f.w .int)
  .eval (.binary ⟨.int,.lvalue,dest⟩ "+=" (var dest f.z .int)
    (.binary ⟨.int,.prvalue,weight⟩ "*" left (iterRead op atVar f.it)))

def traversal (f : Scan) : Stmt :=
  .block [IteratorResult.declaration f.it (f.beginPos) f.o,
    .loop (iterTest (f.left) (f.testOp) (f.right) f.it f.o)
      (.block [accumulate f (f.dest) (f.factor) (f.star) (f.elem),
        .eval (.unary ⟨.int,.lvalue,f.inc⟩ "++" false (var (f.incArg) f.w .int))])
      (iterAdvance (f.stepOp) (f.stepArg) f.it) true]

open Library.Ring.Client

abbrev weightRead (f : Scan) := Fold.weightRead f.w
abbrev multiply (f : Scan) := Fold.multiply f.w f.it
abbrev addCode (f : Scan) := Fold.addCode f.z

variable {f : Scan} {p : Program} {V : View} {I : IteratorView} {m : Memory} {b : Block}
  {it : IteratorResult} {s : Ring.Site} {n j a : Nat} {xs : List Int} {x w y z : Int}
  {γ : GName} {k : Code} {vs : Stack} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem addFinish (f : Scan) (dest : String) (name : m.lookup f.z = .ok (.loc ⟨a,0⟩))
    (slot : Indexed.Slot m ⟨a,0⟩ b 0 .int .live (.num z)) (fits : Fits (z+y)) :
    To p (.live (addCode f dest k) (.num y :: vs) m)
      (.live k vs (put m ⟨a,0⟩ b (.num (z+y)))) :=
  Fold.addFinish dest name slot fits

theorem product (f : Scan) (api : IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
    (name : m.lookup f.it = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (weight : m.lookup f.w = .ok (.loc ⟨a,0⟩))
    (slot : Indexed.Slot m ⟨a,0⟩ b 0 .int .live (.num w)) (fit : Fits (w*x))
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (pos op atVar : String)
    (next : ∀ out, Changes m out 10 (fun _ => False) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
        wp p (.live k (.num (w*x) :: vs) out) (hist ++ derefEvents m) Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.eval (multiply f pos op atVar) :: k) vs m) hist Φ :=
  Fold.product api live active name valid weight slot fit phase room pos op atVar next

end Theseus.Applications.Circular.Loops
