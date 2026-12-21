import Theseus.Framework.Reconstruction
import tests.framework.JointDrain

noncomputable section
namespace Theseus.Tests.JointDrain
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open Applications.Nodes Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program} {m : Memory} {s : Site} {xs : List Node}
  {phase : Phase} {γ : GName} {k : Code} {vs : Stack}

theorem plannedTraversal (γ : GName) (link : Header.Linked library p) (h : Ready m s xs phase)
    (ok : phase = .live ∨ phase = .destroying) (g : Guarded m)
    (room : m.blocks.size + 1 + xs.length ≤ 2^31) (ordinary : Object.Ordinary k) :
    Traversal p position.statement (shell m s 0) k vs (drain m s xs) xs.length
      (fun final out => out = shell final s xs.length)
      (fun _ out => Ready out s [] phase ∧ ∀ j, inside xs j → out.blocks[j]? = some none) := by
  cpp_reconstruct against (Traversal p position.statement (shell m s 0) k vs (drain m s xs) xs.length
      (fun final out => out = shell final s xs.length)
      (fun _ out => Ready out s [] phase ∧ ∀ j, inside xs j → out.blocks[j]? = some none))
  | [] 1 =>
    let M := model γ m s xs phase
    have eq : M.slots (first m xs) = xs.length := cost γ s xs phase ⟨m,rfl⟩ xs
    have lo := laws (γ := γ) (m := m) (xs := xs) (s := s) link ok
    rw [← eq]
    apply lo.traversal (start h g room) ordinary
  | [0] 1 =>
    intro z finish
    have empty := exhausted finish.stop.seen.checked.1
    have last : drain z.state.val s z.rest = drain m s xs := finish.result
    have count : z.paid + z.rest.length = xs.length := finish.stop.seen.holds.1.1
    have ready : Ready z.state.val s z.rest phase := finish.stop.seen.owns.1
    have shellEq : M.tested z = shell z.state.val s z.paid := by
      unfold JointLoop.Model.tested
      simp only [JointLoop.Model.turn,empty,JointLoop.Decision.fee]
      rfl
    rw [empty,drain] at last
    rw [empty] at ready count
    rw [List.length_nil,Nat.add_zero] at count
    change M.tested z = shell (drain m s xs) s (M.slots (first m xs)) ∧
      Ready (M.tested z) s [] phase ∧ ∀ j, inside xs j → (M.tested z).blocks[j]? = some none
    rw [shellEq,eq,←last,←count]
    have restore := exposed ready z.paid
  | [0,0] 1 =>
    refine ⟨rfl,restore.ready ready,?_⟩
  | [0,0,0] 0 =>
    obtain ⟨gone,split,dead⟩ := finish.history.split
    change xs = gone ++ z.rest at split
    rw [empty,List.append_nil] at split
    rintro j ⟨n,mem,own⟩
    have released : z.state.val.blocks[j]? = some none := dead n (split ▸ mem) j own
    exact (restore.prior _ (Array.getElem?_eq_some_iff.mp released).choose).trans released

theorem plannedClear (link : Header.Linked library p) : Offers p .clear := by
  cpp_reconstruct against (Offers p .clear)
  | [] 1 =>
    intro γ m s xs k vs ordinary live _ room info order args given
    have see : heap γ m ∗ (concrete.own γ s xs ∗ IntList.Action.clear.input γ) ⊢
        ⌜Ready m s xs⌝ := by
      dsimp only [concrete]
      iintro ⟨W,P,-⟩
      iapply representation.ready live.1 $$ [$W $P]
    apply Rule.inspect see
  | [0] 1 =>
    intro ready
    change m.blocks.size + (xs.length+1) ≤ 2^31 at room
    let M := model γ m s xs .live
    have init : M.Live (first m xs) := start ready live.2.1 (by omega)
    have lo : M.Laws γ (site link) := laws link (.inl rfl)
    have launch := enter (info := info) link ready ordinary (by omega) given
    have leaveStep : ∀ z, M.Finished γ (site link) (first m xs) z (M.answer (first m xs)) →
        To p (.live (tail k) vs (M.tested z)) (.live k (.unit::vs) (M.returned z)) := by
      intro z _
      rcases z with ⟨u,ys,j⟩
      cases ys <;> exact leave (u := u.val) (s := s) (j := j)
  | [0,0] 2 =>
    have path := lo.rule init (tail := tail k) (exit := fun _ => .value .unit)
      (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch leaveStep
    apply Rule.consequence path
  | [0,0,0] 0 =>
    exact sep_emp.mp
  | [0,0,1] 1 =>
    intro e out word
    apply exists_elim
    intro z
    apply Take.pureLeft
    rintro ⟨done,rfl,rfl,rfl⟩
  | [0,0,1,0] 0 =>
    have empty := exhausted done.stopped
    have spec := effect ready done
    have after : Ready (M.returned z) s [] := by
      have finalReady : Ready z.state.val s z.rest := done.ready.1
      rw [empty] at finalReady
      exact finalReady.transport
        (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _) finalReady.runtime
    change representation γ s z.rest ⊢
      ⌜Exit.value .unit = .value (IntList.Action.clear.result xs) ∧ ([] : Word) = [] ∧
        concrete.live (M.returned z) s [] ∧ Effect m (M.returned z) s xs .clear⌝ ∗
        representation γ s [] ∗ emp
    rw [empty]
    exact sep_intro_emp_valid_left
      (pure_intro ⟨rfl,rfl,after.live (spec.dead 0 live.2.1),spec⟩) sep_emp.mpr

end Theseus.Tests.JointDrain
