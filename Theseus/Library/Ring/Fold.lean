import Theseus.Library.Ring.IteratorDereference

/-! The multiply has two operand orders. One reads the weight
before borrowing the element. The other reads it after the loan
has been returned. The compound assignment follows both. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Fold
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def weightRead (factor : String) (pos : String) : Expr :=
  .cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (var pos factor .int)
def multiply (factor cur : String) (weight op atVar : String) : Expr :=
  .binary ⟨.int,.prvalue,weight⟩ "*" (weightRead factor weight) (iterRead op atVar cur)
def addCode (total : String) (dest : String) (k : Code) :=
  Instr.eval (var dest total .int) :: .binary ⟨.int,.lvalue,dest⟩ "+=" true :: .drop :: k

variable {p : Program} {V : View} {I : IteratorView} {m : Memory} {b : Block}
  {it : IteratorResult} {s : Site} {n j a : Nat} {xs : List Int} {x w y z : Int}
  {γ : GName} {k : Code} {vs : Stack} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem addFinish {total : String} (dest : String) (name : m.lookup total = .ok (.loc ⟨a,0⟩))
    (slot : Slot m ⟨a,0⟩ b 0 .int .live (.num z)) (fits : Fits (z+y)) :
    To p (.live (addCode total dest k) (.num y :: vs) m)
      (.live k vs (put m ⟨a,0⟩ b (.num (z+y)))) := by
  let i : Info := ⟨.int,.lvalue,dest⟩
  have load : Eval p (var dest total .int) m (.loc ⟨a,0⟩) m := Eval.var name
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

theorem product {factor cur : String} (api : IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
    (name : m.lookup cur = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (weight : m.lookup factor = .ok (.loc ⟨a,0⟩))
    (slot : Slot m ⟨a,0⟩ b 0 .int .live (.num w)) (fit : Fits (w*x))
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (pos op atVar : String)
    (next : ∀ out, Changes m out 10 (fun _ => False) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
        wp p (.live k (.num (w*x) :: vs) out) (hist ++ derefEvents m) Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.eval (multiply factor cur pos op atVar) :: k) vs m) hist Φ := by
  let i : Info := ⟨.int,.prvalue,pos⟩
  let l := weightRead factor pos
  let r := iterRead op atVar cur
  have left : Eval p l m (.num w) m := eval_read (Eval.var weight) slot (by simp)
  have ok : ∀ mem, binaryOp mem .int "*" (.num w) (.num x) = .ok (mem,.num (w*x)) := by
    intro mem
    change (arithmetic .int (w*x)).bind (fun v => Except.ok (mem,v)) = _
    rw [arithmetic_int fit]
    rfl
  apply wp_next
  intro u h
  have silent : ∀ u, RollbackTrace.observe
      (.live (.eval (multiply factor cur pos op atVar) :: k) vs m) u = [] := fun _ => rfl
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
    have preserved : out.lookup factor = .ok (.loc ⟨a,0⟩) := by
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
    have flat : callTree? (multiply factor cur pos op atVar) = none := rfl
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

end Theseus.Library.Ring.Client.Fold
