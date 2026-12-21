import Theseus.Framework.PhysicalWalk
import tests.framework.PhysicalSearch
import tests.framework.PhysicalPartial
import tests.framework.partial.Check

/-! Keep the same operation types and entry, exit and spatial adapters.
    The body proof now receives the full edit certificate from the
    strengthened while rule. Each provider uses a separately checked
    effect table. No completed invocation is a premise. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Theseus.Tests.JointSearch
open Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {w : Window D} {m : Memory} {xs : List Int}
  {γ : GName} {k : Code} {vs : Stack}

theorem inferred (link : Header.Linked library p) (inputs : Inputs w m)
    (length : w.first + xs.length = w.last) (phase : Object.Ordinary k)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31) :
    Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs)) := by
  intro info order stack gathered
  apply Rule.inspect (suffix inputs length)
  intro data
  have checked := originalAt (instantiated link .int4)
  have fresh := checked.shape.locals .object
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  let ops := Objects.dictionary checked Selection.int4.layout inputs fresh room
  let P := values γ w w.first xs
  have enter := (launch (i := info) (k := k) inputs fresh (checked.search .object) gathered).trans
    (ops.start k vs)
  have path := (PhysicalSearch.verified (γ := γ) ops P link).rule (start ops P data space)
    (exit := fun i => .value (.num i)) (tail := tail D locs .object k)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) phase enter
    (leave ops P link)
  apply Rule.consequence path (.rfl)
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,_,rfl,rfl,rfl⟩
  have count : (model ops P).finalCount z = Mode.slots .object w.key xs := by
    rw [done.count]
    change 4 + (0 + (model ops P).cost w.first xs) = _
    rw [Nat.zero_add,agrees ops P w.first xs]
    rfl
  rw [JointLoop.Model.returned,count]
  unfold retained
  exact sep_intro_emp_valid_left (pure_intro ⟨rfl,rfl,rfl⟩) .rfl

#print axioms inferred
end Theseus.Tests.JointSearch

namespace Theseus.Tests.JointDrain
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open Applications.Nodes Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program}

theorem inferred (link : Header.Linked library p) : Offers p .clear := by
  intro γ m s xs k vs ordinary live _ room info order args given
  have see : heap γ m ∗ (concrete.own γ s xs ∗ IntList.Action.clear.input γ) ⊢
      ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  apply Rule.inspect see
  intro ready
  change m.blocks.size + (xs.length+1) ≤ 2^31 at room
  let M := model γ m s xs .live
  have init : M.Live (first m xs) := start ready live.2.1 (by omega)
  have lo : Physical.Checked (PhysicalDrain.table m s) M γ (site link) :=
    PhysicalDrain.verified link (.inl rfl)
  have launch := enter (info := info) link ready ordinary (by omega) given
  have leaveStep : ∀ z, M.Finished γ (site link) (first m xs) z (M.answer (first m xs)) →
      To p (.live (tail k) vs (M.tested z)) (.live k (.unit::vs) (M.returned z)) := by
    intro z _
    rcases z with ⟨u,ys,j⟩
    cases ys <;> exact leave (u := u.val) (s := s) (j := j)
  have path := lo.rule init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch leaveStep
  apply Rule.consequence path
  · exact sep_emp.mp
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,_,rfl,rfl,rfl⟩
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

#print axioms inferred
end Theseus.Tests.JointDrain

namespace Theseus.Tests.JointPartial
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList Applications.Nodes
open JointDrain (Mark first)
open Iris Iris.BI
local bi (IProp CppGF)
variable {m : Memory} {s : Site} {a : Addr} {xs : List Node}
  {g : Nat} {key : Int} {γ : GName} {k : Code} {vs : Stack}

theorem inferred (ordinary : Object.Ordinary k) (live : concrete.live m s xs)
    (apart : ¬footprint s xs a.block)
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    Invocation γ program drainDecl.key [.ptr s.loc,.loc a] m
      iprop(representation γ s xs ∗ integer γ a g key) k vs (post γ m s xs a g key) := by
  intro info order args given
  have see : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢ ⌜Ready m s xs⌝ := by
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  have borrowed : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢
      ⌜∃ b, Slot m a b g .int .live (.num key)⌝ := by
    iintro ⟨W,-,K⟩
    iapply Indexed.agreement $$ [$W $K]
  apply Rule.inspect see
  intro ready
  apply Rule.inspect borrowed
  rintro ⟨b,slot⟩
  let D := model γ m s xs a key
  have init : D.Live (first m xs) := start ready live.2.1 apart slot room
  have lo : Physical.Checked (PhysicalPartial.table m s a key) D γ site :=
    PhysicalPartial.verified
  have launch := enter (info := info) ready slot ordinary (by omega) given
  have path := lo.rule init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch (fun z _ => leave z)
  apply Take.rule path (Take.first (Take.self _) (integer γ a g key))
  intro e out word
  apply Take.existsLeft
  intro z
  refine sep_assoc.mp.trans (Take.pureLeft ?_)
  rintro ⟨done,_,rfl,rfl,rfl⟩
  obtain ⟨last,spec⟩ := endpoint done
  change representation γ s z.rest ∗ integer γ a g key ⊢ _
  rw [last]
  exact sep_intro_emp_valid_left
    (pure_intro ⟨rfl,rfl,spec.ready.live (spec.dead 0 live.2.1),spec⟩) .rfl

#print axioms inferred
end Theseus.Tests.JointPartial
