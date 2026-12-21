import RenewFailure
import Theseus.Logic.CheckedBatch
import Theseus.Logic.Transfer

/-! Indexed accounting from failed reservation through retry. The frame
    owns the retained storage, the saved value, the counter and exception.
    Catching by value adds one more scalar, separate from the exception. -/
noncomputable section
namespace Theseus.Tests.Renew.Failure
open Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 4096

def surrounding : Batch :=
  [(ownerKey 1,.owner .auto .int 1),(ownerKey 2,.owner .auto .int 1),
   (cellKey saved,.cell 0 .int .live (.num 7)),(ownerKey 3,.owner .auto .int 1),
   (cellKey n,.cell 0 .int .live (.num 1)),(ownerKey 4,.owner .exception .int 1),
   (cellKey ⟨4,0⟩,.cell 0 .int .live (.num 34))]
def parameter : Batch :=
  [(ownerKey 5,.owner .auto .int 1),(cellKey ⟨5,0⟩,.cell 0 .int .live (.num 34))]
def startKeys : Batch := (cellKey x,.cell 1 .int .reserved .uninit) :: surrounding
def finalKeys : Batch := (cellKey x,.cell 2 .int .live (.num 42)) :: (parameter ++ surrounding)

variable {γ : GName}

theorem issue :
    heap γ {} ⊢ |==> (heap γ atThrow ∗ cell γ x 1 .int .reserved .uninit ∗
      tickets γ surrounding) := by
  refine Batch.issue (xs := startKeys) (P := Valid {}) (Q := Valid atThrow) (by decide) ?_
    (fun k e h => (absent_empty k e h).elim) (fun k e h => (absent_empty k e h).elim)
  intro k e mem
  rcases List.mem_cons.mp mem with eq|other
  · cases eq
    exact .element (a := x) (b := block)
      ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ((checkBatch atThrow surrounding).get rfl).property _ _ other

theorem bindCopy :
    heap γ ended ⊢ |==> (heap γ handling ∗ tickets γ parameter) := by
  refine Batch.issue (xs := parameter) (P := Valid ended) (Q := Valid handling) (by decide)
    ((checkBatch handling parameter).get rfl).property ?_ ?_
  · intro k e valid mem
    obtain ⟨b,h⟩ := valid.present
    have lt : k.1 < 5 := (Array.getElem?_eq_some_iff.mp h).choose
    simp only [parameter,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> contradiction
  intro k e valid
  obtain ⟨b,h⟩ := valid.present
  have lt : k.1 < 5 := (Array.getElem?_eq_some_iff.mp h).choose
  exact valid.transport (show handling.blocks[k.1]? = ended.blocks[k.1]? by
    change (ended.blocks.push _)[k.1]? = ended.blocks[k.1]?
    have ne : k.1 ≠ ended.blocks.size := Nat.ne_of_lt lt
    rw [Array.getElem?_push,ite_eq_right ne]) rfl

def next : Memory := {handling with
  blocks := handling.blocks.setIfInBounds 1 (some {block with generation := 2})}

theorem restart :
    heap γ handling ∗ cell γ x 1 .int .ended .uninit ⊢ |==>
      (heap γ published ∗ integer γ x 2 42) := by
  have old : Memory.IntSlot handling "x" x dead := Memory.intSlot_iff.mp rfl
  have reserve : handling.changeScalar "x" .reuse = .ok (next,x) := rfl
  have change := transition (γ := γ) (g := 1) (ph := .ended) (v := .uninit) reserve old
  simp only [↓reduceIte] at change
  rw [show dead.generation + 1 = 2 from rfl] at change
  have pending : Memory.IntSlot next "x" x {block with generation := 2} :=
    Memory.intSlot_iff.mp rfl
  obtain ⟨out,written,write⟩ := init_slot (γ := γ) (v := .num 42) pending rfl trivial
  rw [show next.initScalar x (.num 42) = .ok published from rfl] at written
  cases written
  have publish : heap γ next ∗ cell γ x 2 .int .reserved .uninit ⊢ |==>
      (heap γ published ∗ integer γ x 2 42) := write
  iintro A
  imod change $$ A with B
  iapply publish $$ B

theorem reclaim :
    heap γ published ∗ integer γ x 2 42 ∗ tickets γ (parameter ++ surrounding) ⊢ |==>
      heap γ empty := by
  apply Batch.retire (xs := finalKeys) (P := Valid published) (Q := Valid empty)
  intro k e valid outside
  obtain ⟨b,h⟩ := valid.present
  have lt : k.1 < 6 := (Array.getElem?_eq_some_iff.mp h).choose
  exfalso
  apply outside
  rcases (show k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5 by omega) with
    h0|h1|h2|h3|h4|h5
  · rw [h0] at h
    cases h
  · rcases valid.single (b := live) h1 rfl rfl with rfl|rfl <;> decide
  · rcases valid.single (b := IntClients.integer "saved" 7) h2 rfl rfl with rfl|rfl <;> decide
  · rcases valid.single (b := IntClients.integer "n" 1) h3 rfl rfl with rfl|rfl <;> decide
  · rcases valid.single (b := Dynamic.Rollback.errorBlock 34) h4 rfl rfl with rfl|rfl <;> decide
  · rcases valid.single (b := {Dynamic.Rollback.errorBlock 34 with storage := .auto})
      h5 rfl rfl with rfl|rfl <;> decide

def Return (p : Program) :=
  ∀ γ Q, iprop(heap γ empty ⊢ wp p
      (.live [.jump .ret,.endCall "main" .int] [.num 42] empty) [] Q) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

theorem handler (Q : Logic.Post)
    (finish : heap γ empty ⊢ wp (source true)
      (.live [.jump .ret,.endCall "main" .int] [.num 42] empty) [] Q) :
    heap γ ended ∗ cell γ x 1 .int .ended .uninit ∗ tickets γ surrounding ⊢ wp (source true)
      (.live (.propagate ex :: unwind true) [.loc n] ended) [] Q := by
  apply To.wp ((toCatch true).trans (retried.trans released))
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,X,F⟩
  imod bindCopy $$ W with ⟨W,A⟩
  imod restart $$ [$W $X] with ⟨W,X⟩
  ihave H := (tickets.append parameter surrounding).2 $$ [$A $F]
  imod reclaim $$ [$W $X $H] with W
  imodintro
  iapply finish $$ W

theorem client : Return (source true) := by
  intro γ Q finish
  apply To.wp (first true)
  change iprop(world γ {} ⊢ _)
  refine of_scalar.trans (BIBase.Entails.trans ?_ wp_update)
  have cancel := Cancel.rule (γ := γ) (p := source true) (vs := [.loc n]) slot abort (scan true)
  change Rule γ (source true) _ atThrow (cell γ x 1 .int .reserved .uninit) _ _
    (fun e out w => iprop(⌜e = .raised ex ∧ out = ended ∧ w = []⌝ ∗
      cell γ x 1 .int .ended .uninit)) at cancel
  iintro W
  imod issue $$ W with ⟨W,X,F⟩
  imodintro
  iapply (cancel.frame (tickets γ surrounding)).use (fun e out w => by
    iintro ⟨W,⟨⟨%facts,X⟩,F⟩⟩
    obtain ⟨rfl,rfl,rfl⟩ := facts
    simp only [resume,List.nil_append]
    iapply handler Q finish $$ [$W $X $F]) $$ [$W $X $F]

theorem verified : VerifiedMain (source true) (· = 42) (fun _ => False) := by
  intro γ
  apply client
  apply (Arguments.mainReturn rfl).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

#print axioms issue
#print axioms bindCopy
#print axioms restart
#print axioms reclaim
#print axioms handler
#print axioms client
#print axioms verified
end Theseus.Tests.Renew.Failure
