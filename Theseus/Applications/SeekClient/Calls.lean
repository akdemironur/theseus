import Theseus.Applications.SeekClient.Exit

/-! Repeated use of a public search contract. The second call keeps the
first call's expired slots and obtains its own frame independently. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File} {n : Nat} {z : Int} {k : Code}

def held (γ : GName) (ok : Conditions f a) (n : Nat) :=
  iprop(heap γ (returned f a n) ∗ values γ ok.window 0 a.full ∗ receipts γ f a)

def slots (a : Input) := a.mode.slots a.key a.xs

theorem callAt (ok : Conditions f a) (spec : Spec p a.d) (phase : Object.Ordinary k)
    (space : (returned f a n).blocks.size + a.mode.room a.xs.length ≤ 2^31)
    (next : held γ ok (n + slots a) ⊢
      wp p (.live k [.num a.answer] (returned f a (n + slots a))) [] (finish z)) :
    held γ ok n ⊢ wp p (.live (.eval (call f a) :: k) [] (returned f a n)) [] (finish z) := by
  have live : Inputs ok.window (returned f a n) :=
    (inputs ok).transport (fun _ lt => Object.holes_at lt n) (inputs ok).data.runtime
  refine spec.framed (left:=a.left) (xs:=a.xs) (right:=a.right) live rfl rfl phase space
    ?_ ?_ [] (finish z) (receipts γ f a) ?_
  · apply Eval.var
    simp [Memory.lookup,bindings,List.lookup,beq_eq_false_iff_ne.mpr ok.names]
    rfl
  · refine Eval.cast (Eval.var ?_) (by decide) rfl
    simp [Memory.lookup,bindings,List.lookup]
    rfl
  intro e out word
  unfold retained
  -- Extract the pure call result while retaining the entire spatial frame.
  refine (sep_mono_right sep_assoc.mp).trans <| sep_left_comm.mp.trans <|
    sep_and.trans <| pure_elim_left ?_
  rintro ⟨rfl,rfl,rfl⟩
  unfold held returned RangeSite.entry at next
  rw [←Method.padded_add] at next
  exact next

theorem small (ok : Conditions f a) (mode : Mode) : mode.room a.xs.length ≤ 23 := by
  have cap := a.capacity
  have size := ok.length
  simp only [Input.full,List.length_append] at size
  cases mode <;> simp [Mode.room,Mode.width,Mode.extra]
  omega

theorem room (ok : Conditions f a) (paid : n ≤ 23) :
    (returned f a n).blocks.size + a.mode.room a.xs.length ≤ 2^31 := by
  have used := small ok a.mode
  unfold returned RangeSite.entry
  rw [Method.padded_size,RangeSite.size]
  have initial : (descriptor f a).bs.size = 2 := rfl
  omega

theorem finishCall (ok : Conditions f a) (spec : Spec p a.d) (paid : n ≤ 23) :
    held γ ok n ⊢ wp p (.live (returnCode f a) [] (returned f a n)) [] (finish a.answer) := by
  apply prepare.wp
  apply callAt ok spec (fun _ _ => rfl) (room ok paid)
  apply (convert ok).wp
  exact leave ok

theorem verify {p : Program} {f : File} {a : Input} (entry : Entry f a p) (ok : Conditions f a) (spec : Spec p a.d) :
    VerifiedMain p (· = a.answer) (fun _ => False) :=
  start (probe:=none) ⟨entry.record,entry.main⟩ ok (fun _ => finishCall (n:=0) ok spec (by decide))

end Theseus.Applications.SeekClient
