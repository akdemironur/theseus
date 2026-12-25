import Theseus.Library.Search.ClientStorage

/-! Allocate and initialize the independent caller's automatic array
and public search arguments. Materialize both sets of permissions. -/
noncomputable section
namespace Theseus.Library.Search.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File}

def finish (a : Input) := results (· = a.answer) (fun _ => False)
def returnCode (f : File) (a : Input) : Code :=
  [.exec (returnStmt f a),.leave,.endCall "main" .int]

theorem Conditions.dataArg (ok : Conditions f a) :
    Eval p (dataArg f a) (ready f a) (.loc ok.window.base) (ready f a) := by
  apply Eval.var
  simp [ready,RangeSite.after,RangeSite.site,descriptor,LocalAggregate.Site.scheduled,
    Memory.schedule,LocalAggregate.Site.named,Memory.lookup,List.lookup,
    beq_eq_false_iff_ne.mpr ok.names]
  rfl

theorem Conditions.rangeArg (ok : Conditions f a) :
    Eval p (rangeArg f a) (ready f a) (.loc ok.window.range) (ready f a) := by
  refine Eval.cast (Eval.var ?_) (by decide) rfl
  simp [ready,RangeSite.after,RangeSite.site,descriptor,LocalAggregate.Site.scheduled,
    Memory.schedule,LocalAggregate.Site.named,Memory.lookup,List.lookup]
  rfl

theorem start (entry : Entry f a p) (ok : Conditions f a)
    (next : ∀ γ, iprop(heap γ (ready f a) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      wp p (.live (returnCode f a) [] (ready f a)) [] (finish a))) :
    VerifiedMain p (· = a.answer) (fun _ => False) := by
  intro γ
  rw [entry.main]
  apply To.wp Arguments.block
  have array : Exec p (arrayStmt f a) (buffer f).before (initialized f a) :=
    Site.typed_execute (s := buffer f) a.d.numeric Nat.one_ne_zero (by change 1 < 2^31; decide)
      ok.extent.2.1 ok.extent.1 (fun z h => literal_num (ok.fits z (.tail _ h)))
  have nz : (descriptor f a).bs.size ≠ 0 := by
    change ((buffer f).blocks.push _).size ≠ 0; simp
  have range : Exec p (rangeStmt f a) (initialized f a) (ready f a) :=
    RangeSite.declare entry.record a.c.rangeLayout nz (by change 2 + 4 ≤ 2^31; decide) rfl
      (by have := ok.extent; omega) (by have := ok.extent; omega) ok.value
  apply To.wp (array (.exec (rangeStmt f a) :: returnCode f a) [])
  apply To.wp (range (returnCode f a) [])
  refine BIBase.Entails.trans of_scalar (BIBase.Entails.trans ?_ wp_update)
  iintro W
  imod ok.array $$ W with ⟨W,O,X⟩
  have fresh := RangeSite.grant (d := a.d) (r := a.request) (γ := γ) nz rfl
  change iprop(heap γ (initialized f a) ⊢ |==> (heap γ (ready f a) ∗
    tickets γ ((descriptor f a).owned a.d a.request))) at fresh
  imod fresh $$ W with ⟨W,Y⟩
  imodintro
  unfold finish receipts at next
  iapply next γ $$ [$W $X $O $Y]

end Theseus.Library.Search.Caller
