import Theseus.Applications.SeekClient.Interface

/-! A caller that requests exactly one specialization. Neither a sibling
implementation nor a contract for an unused iterator is needed. -/
noncomputable section
namespace Theseus.Tests.WindowClient
open Library Library.Search Library.Search.Caller Framework Logic Logic.Indexed
open Applications.SeekClient Iris Iris.BI
local bi (IProp CppGF)

def Loan (p : Program) (key : Template × Mode) : Prop :=
  ∀ {γ : GName} {m : Memory} {k : Code} {vs : Stack} {w : Window key.1} {xs : List Int},
    Inputs w m → w.first + xs.length = w.last → Object.Ordinary k →
    m.blocks.size + key.2.room xs.length ≤ 2^31 →
    Invocation γ p (key.1.fn key.2) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (key.2.slots w.key xs) (.num (result w xs)) [] (values γ w w.first xs))

variable {γ : GName} {a : Input} {f : File} {p : Program}

theorem framed {w : Window a.d} {m : Memory} {k : Code} {vs : Stack}
    (op : Loan p (a.d,a.mode)) (input : Inputs w m)
    (first : a.left.length = w.first) (last : w.first + a.xs.length = w.last)
    (phase : Object.Ordinary k) (space : m.blocks.size + a.mode.room a.xs.length ≤ 2^31)
    (arr : Eval p (dataArg f a) m (.loc w.base) m)
    (rc : Eval p (rangeArg f a) m (.loc w.range) m) :
    Rule γ p (.live (.eval (call f a) :: k) vs m) m (values γ w 0 a.full) k vs
      (retained m (a.mode.slots w.key a.xs) (.num (result w a.xs)) [] (values γ w 0 a.full)) := by
  let keep := iprop(values γ w 0 a.left ∗ values γ w w.last a.right)
  have l := values.split (γ := γ) (w := w) (j := 0) (left := a.left) (xs := a.xs)
  have r := values.split (γ := γ) (w := w) (j := 0) (left := a.left++a.xs) (xs := a.right)
  have L := values.join (γ := γ) (w := w) (j := 0) (left := a.left) (xs := a.xs)
  have R := values.join (γ := γ) (w := w) (j := 0) (left := a.left++a.xs) (xs := a.right)
  simp only [List.length_append,Nat.zero_add,first,last] at l r L R
  have invoke := op (γ := γ) (vs := vs) input last phase space
  unfold call Input.full
  refine ((invoke.template2 arr rc).frame keep).consequence ?_ ?_
  · iintro V
    ihave ⟨B,Y⟩ := r $$ V
    ihave ⟨X,Items⟩ := l $$ B
    unfold keep
    iframe
  · intro e out word
    unfold retained keep
    iintro ⟨⟨H,Items⟩,X,Y⟩
    ihave B := L $$ [$X $Items]
    iframe H
    iapply R $$ [$B $Y]

theorem finishOne (ok : Conditions f a) (op : Loan p (a.d,a.mode)) :
    Applications.SeekClient.held γ ok 0 ⊢ wp p (.live (returnCode f a) [] (returned f a 0)) [] (Applications.SeekClient.finish a.answer) := by
  apply prepare.wp
  have entry : Inputs ok.window (returned f a 0) := inputs ok
  refine framed (f := f) (a := a) op entry rfl rfl (k := afterCall f) (fun _ _ => rfl)
    (room ok (by decide)) ?_ ?_ [] (Applications.SeekClient.finish a.answer) (receipts γ f a) ?_
  · apply Eval.var
    simp [Memory.lookup,bindings,List.lookup,beq_eq_false_iff_ne.mpr ok.names]
    rfl
  · refine Eval.cast (Eval.var ?_) (by decide) rfl
    simp [Memory.lookup,bindings,List.lookup]
    rfl
  intro e out word
  unfold retained
  refine (sep_mono_right sep_assoc.mp).trans <| sep_left_comm.mp.trans <|
    sep_and.trans <| pure_elim_left ?_
  rintro ⟨rfl,rfl,rfl⟩
  apply (Applications.SeekClient.convert (n := slots a) ok).wp
  exact Applications.SeekClient.leave ok

instance single : Aggregate.Interface Loan where
  Arguments := Applications.SeekClient.Request
  interpret := Applications.SeekClient.request
  index q := (q.input.d,q.input.mode)
  accepts q := Applications.SeekClient.accepts q && q.probe.isNone
  answer q := q.input.answer
  Entry p q := Starts p q.file q.input q.probe
  verify := by
    rintro p ⟨f,a,_|x⟩ entry h op
    · have valid := accepted ((Bool.and_eq_true _ _).mp h).1
      exact start entry valid (fun _ => finishOne valid op)
    · simp at h

end Theseus.Tests.WindowClient
