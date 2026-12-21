import ProtocolFrame
import ProtocolLink

/-! Actual first commitments. For the failed pop retain both element
    permissions and the backing array and peer allocation permissions.
    Only the active worker's output allocation is removed. -/
noncomputable section
namespace ProtocolCheck.Frame
open Theseus Framework Library Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def bump : First Cell.config (Cell.model 0) Scalar.rate :=
  ⟨false,(),[],rfl,1,0,1,0,rfl,rfl⟩

def pop : First FIFO.parallel (FIFO.model Setup.parallel.n) QueueCheck.rate :=
  ⟨true,.pop,[.push 20],rfl,.popped false 123,123,[],1,rfl,rfl⟩

abbrev sharedCell := Applications.Protected.resources
abbrev sharedFifo := FIFO.resources Setup.parallel Queue.concrete

def retained (γ : GName) :=
  iprop(owner γ Setup.parallel.site.base.block .auto .int Setup.parallel.n ∗
    owner γ (Setup.parallel.out false).block .auto .int 1)

def missing (γ : GName) := owner γ (Setup.parallel.out true).block .auto .int 1

/-- The split does not consume an independent caller assertion. -/
theorem cell (γ : GName) (F : Assertion) :
    world γ {} ∗ F ⊢ |==> ∃ m v out,
      ⌜bump.Receipt Cell.program m v out⌝ ∗ sharedCell.both γ 1 bump.replied out ∗ F :=
  bump.complete Scalar.plan γ F

theorem fifo (γ : GName) (F : Assertion) :
    world γ {} ∗ F ⊢ |==> ∃ m v out,
      ⌜pop.Receipt program m v out⌝ ∗ sharedFifo.both γ [] pop.replied out ∗ F :=
  pop.complete QueueCheck.plan γ F

theorem lostCell : ¬ bump.Rebuild Cell.program sharedCell (fun _ => iprop(emp)) := by
  apply bump.reject Scalar.plan (lost := sharedCell.frame)
  · exact fun _ => emp_sep.mpr
  · exact fun _ => owner_exclusive

theorem lostOutput : ¬ pop.Rebuild program sharedFifo retained := by
  apply pop.reject QueueCheck.plan (lost := missing)
  · intro γ
    change Setup.Frame Setup.parallel γ ⊢ retained γ ∗ missing γ
    unfold Setup.Frame retained missing
    iintro ⟨B,P,L⟩
    iframe
  · intro γ
    change Setup.Frame Setup.parallel γ ∗ missing γ ⊢ False
    unfold Setup.Frame missing
    iintro ⟨⟨-,-,L⟩,R⟩
    iapply owner_exclusive $$ [$L $R]

theorem lostFifo : ¬ pop.Rebuild program sharedFifo (fun _ => iprop(emp)) := by
  intro all
  apply lostOutput
  intro γ m v out cut
  iintro ⟨H,-⟩
  iapply all γ m v out cut $$ [$H]

/-- Eliminate the initial update to obtain a concrete release boundary,
    independently of any fixed executor or prior witness. -/
theorem obtainReceipt {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat}
    {f : First c d rate}
    (ok : ∀ γ F, iprop(world γ {} ∗ F ⊢ |==> ∃ m v out,
      ⌜f.Receipt p m v out⌝ ∗ r.both γ f.next f.replied out ∗ F)) :
    ∃ m v out, f.Receipt p m v out := by
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜∃ m v out, f.Receipt p m v out⌝) from ?_).trans bupd_elim
  imod Logic.allocate {} with ⟨%γ,W⟩
  have init := sep_emp.mpr.trans (ok γ iprop(emp))
  imod init $$ W with ⟨%m,%v,%out,%cut,-⟩
  imodintro
  ipureintro
  exact ⟨m,v,out,cut⟩

theorem cellReached :
    ∃ m v out s, bump.Receipt Cell.program m v out ∧
      Path Cell.program Cell.config (.boot (initial Cell.program)) (.running s) ∧
      s.current = .live [] [] out ∧ s.owner = none ∧ ¬Race.DataRace s.events ∧
      s.log = [.call false 0 0 (), .commit false 0 1] ∧ out.blocks.size = m.blocks.size := by
  obtain ⟨m,v,out,cut⟩ := obtainReceipt (f := bump) (r := sharedCell) cell
  obtain ⟨s,path,cur,free,_,history⟩ := cut.reached
  exact ⟨m,v,out,s,cut,path,cur,free,path.raceFree,history,cut.size⟩

theorem fifoReached :
    ∃ m v out s, pop.Receipt program m v out ∧
      Path program FIFO.parallel (.boot (initial program)) (.running s) ∧
      s.current = .live [] [] out ∧ s.owner = none ∧ ¬Race.DataRace s.events ∧
      s.log = [.call true 0 123 .pop, .commit true 0 (.popped false 123)] ∧
      (s.workers true).last = 123 ∧ out.blocks.size = m.blocks.size + 1 ∧
      FIFO.parallel.observe true .pop v out = some (.popped false 123,123) := by
  obtain ⟨m,v,out,cut⟩ := obtainReceipt (f := pop) (r := sharedFifo) fifo
  obtain ⟨s,path,cur,free,workers,history⟩ := cut.reached
  exact ⟨m,v,out,s,cut,path,cur,free,path.raceFree,history,by rw [workers]; rfl,cut.size,cut.observed⟩

end ProtocolCheck.Frame
