import tests.framework.partial.Model

/-! The public operation returns the identified suffix and the borrowed
    key under an arbitrary unrelated caller frame. The same endpoint
    records every released block and the exact slot charge. -/
noncomputable section
namespace Theseus.Tests.JointPartial
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList Applications.Nodes
open JointDrain (Mark first)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Memory} {s : Site} {a : Addr} {xs : List Node}
  {g : Nat} {b : Block} {key : Int} {γ : GName} {k : Code} {vs : Stack}
  {info : Info} {order : List Nat} {args : Stack}

def tail (k : Code) : Code := .leave :: .endCall drainDecl.key .void :: .barrier :: k

theorem enter (h : Ready m s xs) (slot : Slot m a b g .int .live (.num key))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (given : gather order args = ([.ptr s.loc,.loc a],vs)) :
    To program (.live (.invoke info drainDecl.key order :: k) args m)
      (.live (loopTest condition iteration .skip ++ tail k) vs (active m s a 0)) := by
  have found : program.funcs.find? (·.name == drainDecl.key) =
      some ⟨drainDecl.key,[⟨"this",.ptr (.record cls),false⟩,⟨keyId,.int,true⟩],
        .void,.seq [.block [position.statement]],true⟩ := drainDecl.found
  have self := callable h (.inl rfl)
  refine (Method.enter_checked (arg := .ref keyId a) rfl found (ordinary m _) self.runtime room
    ⟨b,slot.element⟩ self.derived self.valid self.name given).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  exact Segment.one rfl rfl

theorem leave (z : Mark m) :
    To program (.live (tail k) vs ((model γ m s xs a key).tested z))
      (.live k (.unit::vs) ((model γ m s xs a key).returned z)) := by
  rw [JointLoop.Model.tested,JointLoop.Model.store,Method.padded_add,
    JointLoop.Model.returned,JointLoop.Model.finalCount,fee]
  change To program (.live (tail k) vs (active z.state.val s a (z.paid+1)))
    (.live k (.unit::vs) (Method.padded z.state.val (1+(z.paid+1))))
  rw [Nat.add_comm 1 (z.paid+1)]
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.padded (Method.frame cls s.loc (.ref keyId a) z.state.val) (z.paid+1))) ?_ rfl ?_
  · change [fallthrough drainDecl.key .void _ _ _] = _
    simp [fallthrough,show drainDecl.key ≠ "main" by decide]
    rfl
  exact (Method.leave_padded rfl (z.paid+1)).trans (Segment.one rfl rfl)

structure Result (m out : Memory) (s : Site) (xs : List Node) (key : Int) : Prop where
  ready : Ready out s (suffix key xs)
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + (2*(consumed key xs).length+2)
  bound : out.blocks.size ≤ 2^31
  locals : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  outside : ∀ j, j < m.blocks.size → ¬footprint s xs j → out.blocks[j]? = m.blocks[j]?
  released : ∀ j, inside (consumed key xs) j → out.blocks[j]? = some none
  kept : ∀ j, inside (suffix key xs) j → out.blocks[j]? = m.blocks[j]?

theorem endpoint {z : Mark m} (done : (model γ m s xs a key).Cleanup (first m xs) z) :
    z.rest = suffix key xs ∧ Result m ((model γ m s xs a key).returned z) s xs key := by
  let D := model γ m s xs a key
  have stopped := done.stopped
  rw [flag] at stopped
  have last : z.rest = suffix key xs := by
    refine Eq.trans ?_ (show suffix key z.rest = suffix key xs from done.result)
    cases rem : z.rest with
    | nil => rfl
    | cons n ys =>
      have eq : key = n.value := by
        rw [rem] at stopped
        simpa [keepGoing] using stopped
      simp [suffix,eq]
  have finalReady : Ready z.state.val s z.rest := done.ready.1
  have ready : Ready (D.returned z) s z.rest :=
    finalReady.transport (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _) finalReady.runtime
  have count : D.finalCount z = 2*(consumed key xs).length+2 := by
    rw [done.count]
    change 1 + (0 + D.cost ⟨m,rfl⟩ xs) = _
    rw [cost]
    omega
  refine ⟨last,last ▸ ready,done.scopes,done.total.trans (congrArg (m.blocks.size + ·) count),
    done.bound,done.locals,done.dead,done.outside,?_,?_⟩
  · obtain ⟨gone,split,retired⟩ := done.split
    change xs = gone ++ z.rest at split
    rw [last] at split
    have eq : gone = consumed key xs := List.append_cancel_right (split.symm.trans (partition key xs))
    rintro j ⟨n,mem,own⟩
    exact retired n (eq ▸ mem) j own
  · rintro j ⟨n,mem,own⟩
    exact done.kept n (last ▸ mem) j own

def post (γ : GName) (m : Memory) (s : Site) (xs : List Node) (a : Addr) (g : Nat) (key : Int) :
    Ensures := fun e out word => iprop(
      ⌜e = .value .unit ∧ word = [] ∧ concrete.live out s (suffix key xs) ∧ Result m out s xs key⌝ ∗
      representation γ s (suffix key xs) ∗ integer γ a g key)

theorem drainUntil (ordinary : Object.Ordinary k) (live : concrete.live m s xs)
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
  have lo : D.Laws γ site := laws
  have launch := enter (info := info) ready slot ordinary (by omega) given
  have path := lo.rule init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch (fun z _ => leave z)
  apply Take.rule path (Take.first (Take.self _) (integer γ a g key))
  intro e out word
  apply Take.existsLeft
  intro z
  refine sep_assoc.mp.trans (Take.pureLeft ?_)
  rintro ⟨done,rfl,rfl,rfl⟩
  obtain ⟨last,spec⟩ := endpoint done
  change representation γ s z.rest ∗ integer γ a g key ⊢ _
  rw [last]
  exact sep_intro_emp_valid_left
    (pure_intro ⟨rfl,rfl,spec.ready.live (spec.dead 0 live.2.1),spec⟩) .rfl

#print axioms laws
#print axioms drainUntil
end Theseus.Tests.JointPartial
