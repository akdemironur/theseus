import Theseus.Framework.Automatic.Read

/-! Compose ordinary command cuts, preserving arbitrary Iris frames. A
    checkpoint can inspect physical slots using the live ledger and
    resources. It cannot manufacture a new resource or change the heap. -/
noncomputable section
namespace Theseus.Tests.Replacement
open Logic Logic.Indexed Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {xs ys zs : List α}
  {n cost t u : Nat} {s yes : Stmt} {ss tail : List Stmt} {e : Expr}
  {P Q : Memory → Prop} {k : Code}

def Span (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (ss : List Stmt)
    (ys : List α) (t : Nat) (P : Memory → Prop) :=
  ∀ {m rest} (γ : GName) (k : Code), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (ss.map Instr.exec ++ k) [] m) m (L.resources γ xs) k []
      (fun exit out w => iprop(⌜exit = .fall ∧ w = [] ∧ Frame L ys rest t out ∧ P out⌝ ∗
        L.resources γ ys))

theorem Span.inspect (see : ∀ {m rest γ}, Frame L xs rest n m →
    iprop(heap γ m ∗ L.resources γ xs ⊢ ⌜P m⌝)) :
    Span L p xs n [] xs n P := by
  intro m rest γ k h _
  refine Rule.inspect (see h) fun fact => ?_
  refine Rule.lift (exit := .fall) (out := m) (word := []) Segment.refl ?_
  iintro ⟨W,A⟩
  imodintro
  iframe W A
  ipureintro
  exact ⟨rfl,rfl,h,fact⟩

theorem ordinaryTail (ss : List Stmt) (ok : Object.Ordinary k) :
    Object.Ordinary (ss.map Instr.exec ++ k) := by
  induction ss with
  | nil => exact ok
  | cons _ _ ih => exact ih

theorem Span.cons (line : Command L p xs n s ys cost) (more : Span L p ys (n+cost) ss zs t P) :
    Span L p xs n (s :: ss) zs t P := by
  intro m rest γ k h ordinary hist post R next
  apply line γ _ h (ordinaryTail ss ordinary) hist post R
  intro exit out w
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  simp only [resume,List.append_nil]
  iapply more γ k after ordinary hist post R next $$ [$W $A $F]

/-- Preserve the intermediate machine state in the pure report. Resources
    at that point are consumed by the second span, never duplicated. -/
theorem Span.join (left : Span L p xs n ss ys t P) (right : Span L p ys t tail zs u Q) :
    Span L p xs n (ss ++ tail) zs u (fun out => (∃ mid, P mid) ∧ Q out) := by
  intro m rest γ k h ordinary hist post R next
  rw [List.map_append,List.append_assoc]
  apply left γ _ h (ordinaryTail tail ordinary) hist post R
  intro exit mid w
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after,leftFact⟩ := facts
  simp only [resume,List.append_nil]
  iapply right γ k after ordinary hist post R (fun e out word => by
    iintro ⟨W,⟨%facts,B⟩,F⟩
    obtain ⟨rfl,rfl,final,rightFact⟩ := facts
    iapply next .fall out []
    dsimp only
    iframe W B F
    ipureintro
    exact ⟨rfl,rfl,final,⟨mid,leftFact⟩,rightFact⟩) $$ [$W $A $F]

theorem guardFalse (test : Framework.Automatic.Expression L p xs n e (boolean false) ys cost) :
    Command L p xs n (.branch e yes .skip) ys cost := by
  intro m rest γ k h ordinary hist post R next
  let branch := Instr.choose e.info [.exec yes] [.exec .skip] :: k
  have go : To p (.live (.exec (.branch e yes .skip) :: k) [] m)
      (.live (.eval e :: branch) [] m) := Segment.one rfl rfl
  apply go.wp
  apply test γ branch [] h (fun _ _ => ordinary _ _) hist post R
  intro exit out w
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  have choose : To p (.live branch [boolean false] out)
      (.live (.exec .skip :: k) [] out) := Segment.one rfl rfl
  simp only [resume,List.append_nil]
  iapply (choose.trans (Exec.skip _ _)).wp (next .fall out [])
  unfold result
  iframe W A F
  ipureintro
  exact ⟨rfl,rfl,after⟩

/-- Distinguish an in-bounds tombstone from an out-of-range lookup. -/
theorem gone {m : Memory} {rest : List Scope} {j : Nat}
    (h : Frame L xs rest n m) (bound : j < n) (outside : ¬L.owns xs j) :
    m.blocks[j]? = some none := by
  have lt := h.size.symm ▸ bound
  rw [Array.getElem?_eq_some_getElem _ _ lt]
  cases step : m.blocks[j] with
  | none => rfl
  | some b => exact (outside (h.cover j b (Array.getElem?_eq_some_iff.mpr ⟨lt,step⟩))).elim

#print axioms Span.inspect
#print axioms Span.cons
#print axioms Span.join
#print axioms guardFalse
#print axioms gone
end Theseus.Tests.Replacement
