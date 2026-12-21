import PublicCalls

/-! The public client has one return statement. It leaves the exact
combined bill and history available before the final return. -/
noncomputable section
namespace PublicCalls
open Theseus Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def tail : Code := [.jump .ret,.leave,.endCall "main" .int]
def base := ({} : Memory).enter

structure Entry (p : Program) (s : Site) (first second : String) (n : Int) : Prop where
  body : initial p = .live
    [.exec (.block [.ret (some (s.expr first second n))]),.endCall "main" .int] [] {}
  literalValue : literal s.argument n = .num n
  types : s.inner.ty = .int ∧ s.outer.ty = .int ∧ s.argument.ty = .int

def Complete (p : Program) (r : Result) : Prop :=
  ∀ γ (post : Logic.Post), (∀ out, Changes base out r.slots (fun _ => False) →
    iprop(heap γ out ⊢ wp p (.live tail [.num r.value] out) (r.events 1) post)) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] post)

variable {p : Program} {first second : String} {n : Int} {s : Site} {a b : Result}

theorem client (entry : Entry p s first second n) (one : Contract p first n a)
    (two : Contract p second a.value b) (room : 1 + (a.slots + b.slots) ≤ 2^31) :
    Complete p (thenResult a b) := by
  intro γ post finish
  rw [entry.body]
  apply To.wp Arguments.block
  have ret : To p (.live [.exec (.ret (some (s.expr first second n))),.leave,.endCall "main" .int] [] base)
      (.live (.eval (s.expr first second n) :: tail) [] base) := Segment.one rfl rfl
  apply ret.wp
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := base) (fun _ _ h => h) rfl) ?_
  have run := nested (γ := γ) (k := tail) (vs := []) (m := base) one two entry.literalValue
    rfl (by decide) room (fun _ _ => rfl)
  refine BIBase.Entails.trans ?_ (run.use ?_)
  · iintro H
    iframe
  intro e out word
  dsimp only [Result.post]
  iintro ⟨W,%facts⟩
  obtain ⟨rfl,rfl,changed⟩ := facts
  simp only [List.nil_append,resume,show base.blocks.size = 1 from rfl]
  iapply finish out changed $$ W

theorem Complete.verified (run : Complete p a) :
    VerifiedMain p (· = a.value) (fun _ => False) := by
  intro γ
  apply run
  intro out change
  have empty : out.actions = [] := by
    simp [Memory.actions,change.scopes,base,Memory.enter,Memory.interleaveExits]
  have prior : out.leave.actions = [] := by
    simp [Memory.actions,Memory.leave,change.scopes,base,Memory.enter,Memory.interleaveExits]
  apply To.wp (Arguments.jumpScope empty)
  apply To.wp (Arguments.mainReturn prior)
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

#print axioms client
#print axioms Complete.verified
end PublicCalls
