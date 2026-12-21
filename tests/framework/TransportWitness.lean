import TransportSource

/-! Simultaneously admissible physical and indexed resources at the local
    destruction cut. A's value is a parameter. The two source layouts both
    assign the same spelling to their only field. No claim about reaching
    this local state from the executable entry point is needed here. -/
noncomputable section
namespace TransportWitness
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport Theseus.Library
open Iris Iris.BI
local bi (IProp CppGF)

def total : Accumulator.Site := ⟨"total",1,2⟩
def receiver : Unique.Site := ⟨"receiver",4,5⟩
def held : Unique.Holding := some (3,17)

def payload : Block :=
  { storage := .dynamic false, ty := some .int, size := 1, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 17) }

def data (n : Int) := (∅ : Std.TreeMap Nat Value).insert 0 (.num n)

def start (n : Int) : Memory :=
  { blocks := #[none,some total.header,some (total.image (data n)),some payload,
      some ((OwnerDestroy.cell receiver).header .live),
      some (receiver.image (Unique.targetOf held))]
    scopes := [{ names := [(total.id,total.loc)], owned := [total.root], exits := [("",.loc total.loc)] }] }

abbrev target (n : Int) := ShiftTest.b.action.memory (start n)

theorem room (n : Int) : (start n).blocks.size + 2 ≤ 2^31 := by
  change 8 ≤ 2^31
  decide

theorem readyA (n : Int) : Accumulator.Ready (start n) total n :=
  ⟨⟨⟨by decide,rfl,by decide,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,by decide,data n,rfl⟩,
    ⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩

theorem readyB (n : Int) : OwnerDestroy.Ready (start n) receiver (Unique.targetOf held) :=
  ⟨by decide,by decide,rfl,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    payload,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem supportA (n : Int) : Accumulator.Supports (start n) total := (readyA n).toSupports
theorem supportB (n : Int) : OwnerDestroy.Supports (start n) receiver (Unique.targetOf held) :=
  (readyB n).supports

theorem supportsAB (n : Int) :
    Accumulator.Supports (target n) total ∧
    TransportSource.SupportsB (target n) receiver (Unique.targetOf held) :=
  ⟨TransportSource.outsideB (supportA n),TransportSource.supportB (supportB n)⟩

theorem bindings (n : Int) :
    ShiftTest.aField.field.id = ShiftTest.bField.field.id ∧
    ShiftTest.aField.field.id ≠ ShiftTest.bMapped.field.id ∧
    (target n).lookup total.id = .ok (.loc total.loc) ∧
    (target n).member (.loc total.loc) TransportSource.fieldAB.field.id = .ok (.loc total.field) ∧
    (target n).member (.loc receiver.loc) ShiftTest.bMapped.field.id = .ok (.loc receiver.field) ∧
    (target n).load (.loc total.field) = .ok (.num n) ∧
    (target n).load (.loc receiver.field) = .ok (.ptr ⟨3,0⟩) ∧
    (target n).load (.loc ⟨3,0⟩) = .ok (.num 17) := by
  refine ⟨rfl,by decide,rfl,?_,?_,?_,?_,?_⟩ <;> simp [target,Action.memory,start] <;> rfl

def batch (n : Int) : Batch :=
  OwnerDestroy.resources receiver held ++ Accumulator.resources total n

theorem disjoint (n : Int) : ((batch n).map Prod.fst).Nodup := by
  change ((batch 0).map Prod.fst).Nodup
  decide

theorem physical (n : Int) : ∀ k e, (k,e) ∈ batch n → Valid (start n) k e := by
  intro k e mem
  simp only [batch,OwnerDestroy.resources,OwnerDestroy.record,held,Unique.payload,
    Accumulator.resources,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := (OwnerDestroy.cell receiver).header .live)
      ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .allocation (b := receiver.image (Unique.targetOf held)) ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .element (readyB n).field
  · exact .allocation (b := payload) ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .element (b := payload) ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  · exact .allocation (b := total.header) ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .allocation (b := total.image (data n)) ⟨by decide,rfl,rfl,rfl,rfl⟩
  · exact .element (readyA n).slot

theorem issued (γ : GName) (n : Int) :
    heap γ {} ⊢ |==> (heap γ (start n) ∗
      tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total n) := by
  have issue : heap γ {} ⊢ |==> (heap γ (start n) ∗ tickets γ (batch n)) :=
    Batch.issue (disjoint n) (physical n)
      (fun k e h => (absent_empty k e h).elim) (fun k e h => (absent_empty k e h).elim)
  unfold batch at issue
  unfold Accumulator.own
  iintro W
  imod issue $$ W with ⟨W,H⟩
  imodintro
  iframe W
  iapply (tickets.append _ _).1 $$ H

theorem issuedAB (γ : GName) (n : Int) :
    heap γ {} ⊢ |==> (heap γ (target n) ∗
      tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total n) := by
  rw [ShiftTest.b.action.heap_eq]
  exact issued γ n

theorem freshAB (n : Int) :
    ⊢ |==> ∃ γ, heap γ (target n) ∗ tickets γ (OwnerDestroy.resources receiver held) ∗
      Accumulator.own γ total n := by
  have init : ⊢ |==> ∃ γ, heap γ {} := inventory.allocate _
  imod init with ⟨%γ,W⟩
  imod issuedAB γ n $$ W with H
  imodintro
  iexists γ
  iexact H

/-- Both source and target checks refer to the same public tickets. The
    observer is expected to return 7 for this instantiation. A stale value
    and a duplicate dynamic allocation ticket fail distinct premises. -/
theorem controls :
    Accumulator.Bound 7 ∧
    (checkBatch (start 7) (batch 7)).isSome = true ∧
    (checkBatch (target 7) (batch 7)).isSome = true ∧
    (checkBatch (target 7) (batch 6)).isSome = false ∧
    ¬ (((ownerKey 3,.owner (.dynamic false) .int 1) :: batch 7).map Prod.fst).Nodup := by
  exact ⟨by unfold Accumulator.Bound; decide,rfl,by decide +kernel,by decide +kernel,by decide⟩

#print axioms room
#print axioms readyA
#print axioms readyB
#print axioms supportsAB
#print axioms bindings
#print axioms issued
#print axioms issuedAB
#print axioms freshAB
#print axioms controls
end TransportWitness
