import Theseus.Framework.Continuation
import Theseus.Library.Mini.ClientNoGrowth

namespace Theseus.Applications.Reusing
open Library Library.Mini Library.Mini.Caller Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {c : Views} {g : File} {a : Input}

theorem supported (g : File) (a : Input) :
    let k := (redundant g 33 a.noOps).map Instr.exec ++
      [.exec (.ret (some (answer g (33+a.noOps.length)))),.leave,.endCall "main" .int]
    Object.Ordinary k ∧ Safe k ∧ Free k := by
  generalize redundant g 33 a.noOps = ss
  induction ss with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | cons _ _ ih => exact ⟨ih.1,ih.2.1,ih.2.2⟩

theorem retire {d : Owners} {q : Mini.State} {m : Memory} {b : Budget}
    {γ : GName} {k : Code} {w : Word} {Φ : Post} {vs : Stack}
    {ptr : Saved} {r : Plan} (spec : Spec p c) (legal : b.Legal)
    (live : Frame c g d (some ptr) q m) (same : q.plan = r)
    (budget : m.blocks.size + 2*q.size + 4 ≤ 2^31)
    (next : ∀ out word, out.scopes = [{}] → EmptyScope.reclaimed out →
      heap γ out ⊢ Logic.wp p (.live k vs out) word Φ) :
    heap γ m ∗ c.loan γ d q b ∗ d.sources c γ r ∗ ptr.rights γ ⊢
      Logic.wp p (.live (.leave :: k) vs m) w Φ := by
  subst r
  exact close spec live legal budget next

set_option maxHeartbeats 4000000 in
theorem complete (entry : Caller.Entry p g a) (ok : Valid g a) (spec : Spec p c) :
    Complete p a.answer := by
  intro γ Φ last
  unfold Caller.Entry script at entry
  simp only [List.append_assoc] at entry
  refine enterScript _ entry spec ok ?_
  simp only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  intro d m h room x y
  have ⟨ord,safe,free⟩ := supported g a
  refine fill spec ok h x y ?_ ?_ room ?_
  · exact ord
  · exact safe
  intro q u word after pair size
  obtain ⟨item,view,val⟩ := pair.first
  have small := ok.prefixSize
  unfold rollback reuse
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  have budget := ok.room
  repeat
    cpp_compose [aliasPush spec ok, answerRule spec ok, Saved.captureFirst (x := item) spec ok,
      copyAttemptRule (x := item) spec ok, moveAttemptRule (x := item) spec ok,
      reserves spec ok, setCounter spec ok, successfulMove spec ok] using (
        first
        | assumption
        | rfl
        | exact ord
        | exact safe
        | exact free
        | exact ok.noGrowth
        | exact fun _ _ => rfl
        | exact negative
        | exact Caller.literal (by unfold Fits; omega)
        | (unfold Fits; omega)
        | omega
        | (apply Eq.trans <;> assumption))
    intros
  cpp_compose [retire spec (Input.legal ok)] using (
    first | assumption | omega | (apply Eq.trans <;> assumption))
  exact last

theorem verify (entry : Caller.Entry p g a) (ok : Valid g a) (spec : Spec p c) :
    VerifiedMain p (· = a.answer) (fun _ => False) :=
  (complete entry ok spec).verified

end Theseus.Applications.Reusing
