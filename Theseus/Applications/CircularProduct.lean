import Theseus.Applications.CircularFill
import Theseus.Library.Ring.IteratorDereference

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

def weightRead (f : Scan) (pos : String) : Expr :=
  .cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (var pos f.w .int)
def multiply (f : Scan) (weight op atVar : String) : Expr :=
  .binary ⟨.int,.prvalue,weight⟩ "*" (weightRead f weight) (iterRead op atVar f.it)
def addCode (f : Scan) (dest : String) (k : Code) :=
  Instr.eval (var dest f.z .int) :: .binary ⟨.int,.lvalue,dest⟩ "+=" true :: .drop :: k

variable {f : Scan} {p : Program} {V : View} {I : IteratorView} {m : Memory} {b : Block}
  {it : IteratorResult} {s : Ring.Site} {n j a : Nat} {xs : List Int} {x w y z : Int}
  {γ : GName} {k : Code} {vs : Stack} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem addFinish (f : Scan) (dest : String) (name : m.lookup f.z = .ok (.loc ⟨a,0⟩))
    (slot : Indexed.Slot m ⟨a,0⟩ b 0 .int .live (.num z)) (fits : Fits (z+y)) :
    To p (.live (addCode f dest k) (.num y :: vs) m)
      (.live k vs (put m ⟨a,0⟩ b (.num (z+y)))) := by
  let i : Info := ⟨.int,.lvalue,dest⟩
  have load : Eval p (var dest f.z .int) m (.loc ⟨a,0⟩) m := Eval.var name
  refine (load _ _).trans ?_
  refine To.step (u := .live (.drop :: k) (.loc ⟨a,0⟩ :: vs)
    (put m ⟨a,0⟩ b (.num (z+y)))) ?_ rfl (Segment.one rfl rfl)
  change [applyBinary i "+=" true (.drop :: k) (.loc ⟨a,0⟩ :: .num y :: vs) m] = _
  have add : binaryValue m .int ("+=".dropEnd 1).copy (.num z) (.num y) = .ok (.num (z+y)) := by
    rw [show ("+=".dropEnd 1).copy = "+" by decide +kernel]
    exact arithmetic_int fits
  have ok : binaryOp m .int "+=" (.loc ⟨a,0⟩) (.num y) =
      .ok (put m ⟨a,0⟩ b (.num (z+y)),.loc ⟨a,0⟩) := by
    simp [binaryOp,show isAssign "+=" = true by rfl,slot.modifiable,
      slot.load (by intro eq; cases eq),add,slot.write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,i,ok]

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
      wp p (.live (.eval (multiply f pos op atVar) :: k) vs m) hist Φ := by
  let i : Info := ⟨.int,.prvalue,pos⟩
  let l := weightRead f pos
  let r := iterRead op atVar f.it
  have left : Eval p l m (.num w) m := eval_read (Eval.var weight) slot (by simp)
  have ok : ∀ mem, binaryOp mem .int "*" (.num w) (.num x) = .ok (mem,.num (w*x)) := by
    intro mem
    change (arithmetic .int (w*x)).bind (fun v => Except.ok (mem,v)) = _
    rw [arithmetic_int fit]
    rfl
  apply wp_next
  intro u h
  have silent : ∀ u, RollbackTrace.observe
      (.live (.eval (multiply f pos op atVar) :: k) vs m) u = [] := fun _ => rfl
  rw [silent,List.append_nil]
  cases h with
  | binary plan =>
    rw [← plan_iff.mp plan]
    change _ ⊢ wp p (.live (.eval l :: .eval r :: .binary i "*" false :: k) vs m) hist Φ
    apply (left _ _).wp
    refine readAt (k := .binary i "*" false :: k) api live active name valid
      (fun _ _ => phase _ _) room op atVar ?_
    intro out step
    apply To.wp _ (next out step)
    refine Segment.one ?_ rfl
    change [applyBinary i "*" false k (.num x :: .num w :: vs) out] = _
    simp [applyBinary,operands,i,ok]
  | rightFirst =>
    refine readAt (k := .eval l :: .binary i "*" true :: k) api live active name valid
      (fun _ _ => phase _ _) room op atVar ?_
    intro out step
    have preserved : out.lookup f.w = .ok (.loc ⟨a,0⟩) := by
      simpa only [Memory.lookup,step.scopes] using weight
    have later : Eval p l out (.num w) out :=
      eval_read (Eval.var preserved) (slot.transport
        (step.same _ (Array.getElem?_eq_some_iff.mp slot.present).choose (by simp))
        (step.runtime slot.runtime)) (by simp)
    apply (later _ _).wp
    apply To.wp _ (next out step)
    refine Segment.one ?_ rfl
    change [applyBinary i "*" true k (.num w :: .num x :: vs) out] = _
    simp [applyBinary,operands,i,ok]
  | interleave _ ht _ | nestedOrder _ ht _ _ _ =>
    have flat : callTree? (multiply f pos op atVar) = none := rfl
    unfold multiply at flat
    rw [flat] at ht
    contradiction
  | scalarOrder _ reg _ =>
    cases reg.2.1 with
    | binary _ _ _ right =>
      cases right with
      | cast _ _ inner =>
        cases inner with
        | invoke _ _ arg => cases arg

end Theseus.Applications.Circular.Loops
