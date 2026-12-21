import CountValidation
import CountExpressions

/-! Call in a supplied memory using the actual selected operands. The
examples below use the four separate caller cuts, with no assumption that
the cuts form a single execution of the enclosing function. -/
namespace Theseus.Tests.CountAtSite
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection CountExpressions
open Library Logic Logic.Iter Logic.Indexed

abbrev Site (t : Kind) (r : Mode) (m : Memory) :=
  Validation.Located (dict t r) m (varId t r 0) (varId t r 1) (key t) (values t)

variable {t : Kind} {r : Mode} {m : Memory}

theorem arguments (h : Site t r m) :
    Eval Pair.a (left t r) m (.loc h.w.it.loc) m ∧
    Eval Pair.a (right t r) m (.loc h.w.stop.loc) m ∧
    Eval Pair.a (needle t r) m (.num h.w.key) m := by
  refine ⟨Eval.var h.left,Eval.cast (Eval.var h.right) (by decide) rfl,?_⟩
  rw [h.value]
  unfold needle
  have act : literal (Dict.info (callSites t r).literal t.ty) (key t) = .num (key t) := by
    cases t
    · change convert .int 2 = .num 2
      simp [convert,Ty.modulus,Ty.bits,Ty.signed,show (Ty.int == Ty.bool) = false by rfl]
    · rfl
  rw [← act]
  exact Eval.lit

theorem rule (h : Site t r m) {γ : Iris.GName} {k : Code} {vs : Stack}
    (phase : Object.Ordinary k) {e : Expr}
    (actual : (Occurrence.Node.stmt caller.fn.body).atPath [slot t r,0] = some (.expr e)) :
    Rule γ Pair.a (.live (.eval e :: k) vs m) m
      (borrowed γ h.w h.w.first (values t)) k vs (result γ h.w m (values t)) := by
  cases actual.symm.trans (CountExpressions.site t r).resolves
  obtain ⟨_,_,_,_,_,_,ok⟩ := CountCallSelection.agreement t r (CountCallSelection.decision t r)
  obtain ⟨l,b,z⟩ := arguments h
  exact ok.implementation.apply h.input phase l b z

theorem evaluate (h : Site t r m) {k : Code} {vs : Stack} (phase : Object.Ordinary k) :
    ∃ out, Count.Final h.w m out ∧
      To Pair.a (.live (.eval (expression t r) :: k) vs m)
        (.live k (.num ((values t).count h.w.key) :: vs)
          (Method.padded out ((dict t r).slots (values t).length))) := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := CountCallSelection.agreement t r (CountCallSelection.decision t r)
  obtain ⟨l,b,z⟩ := arguments h
  exact ok.provider.evaluate (i := info t r) ok h.prepared h.input.small h.input.room phase l b z

def fixture (t : Kind) (r : Mode) : Site t r (memory t r) :=
  Validation.locate (dict t r) (memory t r) (varId t r 0) (varId t r 1) (key t) (values t)
    (by cases t <;> cases r <;> rfl)

theorem exactRange (t : Kind) (r : Mode) : (fixture t r).w = range t r := by
  cases t <;> cases r <;> rfl

theorem atOriginal (t : Kind) (r : Mode) :
    Inputs (range t r) (memory t r) (values t) ∧
    Suffix (range t r) (memory t r) (range t r).first (values t) (CountRuns.ptr (dict t r) 0) := by
  apply Validation.sound
  cases t <;> cases r <;> rfl

/-- Include a nonzero first index, sparse default values and empty slices. -/
theorem shifted (t : Kind) (r : Mode) (e : CountRuns.Example) :
    let d := dict t r
    Validation.check (CountRuns.range d e) (CountRuns.memory d e) (CountRuns.data d e) = true := by
  cases t <;> cases r <;> cases e <;> rfl

private def d := dict .signed .object

private def accepts (m : Memory) (xs : List Int) : Bool :=
  (Validation.locate? d m (varId .signed .object 0) (varId .signed .object 1) 2 xs).isSome

private def edit (i : Nat) (b : Block) : Memory :=
  let m := memory .signed .object
  {m with blocks := m.blocks.setIfInBounds i (some b)}

/-- Same hit count and length, different second and third elements. -/
theorem wrongOrder : accepts (memory .signed .object) [2,2,1,2] = false := rfl

theorem sharedField : accepts (edit 5 (CountRuns.record d 2)) (values .signed) = false := rfl

theorem wrongOwner :
    accepts (edit 3 (Method.param d.ptr (.ptr ⟨4,4⟩))) (values .signed) = false := rfl

/-- An old range is stale after a field generation change. A fresh lookup
would intentionally select the new generation. -/
theorem stale : Validation.check (range .signed .object)
    (edit 2 {CountRuns.ptr d 0 with generation := 1}) (values .signed) = false := rfl

#print axioms arguments
#print axioms rule
#print axioms evaluate
#print axioms exactRange
#print axioms atOriginal
#print axioms shifted
#print axioms wrongOrder
#print axioms sharedField
#print axioms wrongOwner
#print axioms stale
end Theseus.Tests.CountAtSite
