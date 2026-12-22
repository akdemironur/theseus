import BadOwnerBinding
import BadOwnerWitness
import OwnerComplete

/-! Refute the provider obligation itself at each executable. Rebuild
    both startup paths, support and inventory on the new programs. Use
    the unchanged open callers under a hypothetical transfer guarantee. -/
noncomputable section
namespace Owner.Bad
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework Theseus.Library
open Owner.Client Owner.Provider Owner.Install OwnerDestroy
open Unique.Caller (allocate null)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def reset := cpp_select% (select Pair.badOwnerB_declarations (.method "OwnerCell" "reset")
  (some "void (int *) noexcept"))
def adopt := cpp_select% (select Pair.badOwnerB_declarations (.constructor "OwnerCell")
  (some "void (int *) noexcept"))

/-- Keep each refutation independent of the other executable. -/
theorem linkedTransfer : Header.Linked Pair.badOwnerB Pair.badTransferB := by
  constructor <;> first | rfl | decide +kernel

theorem linkedRecovery : Header.Linked Pair.badOwnerB Pair.badRecoverB := by
  constructor <;> first | rfl | decide +kernel

def plain : OwnerReset.Source.Selected Pair.badTransferB OwnerReset.Source.rest :=
  ⟨Pair.badTransferB_declarations,reset.link linkedTransfer,adopt.link linkedTransfer,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def recovering : OwnerReset.Source.Selected Pair.badRecoverB OwnerReset.Source.rest :=
  ⟨Pair.badRecoverB_declarations,reset.link linkedRecovery,adopt.link linkedRecovery,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem install {p : Program} (code : OwnerReset.Source.Selected p OwnerReset.Source.rest)
    (drop : dropB.In p 0 1) (get : Reads p Move.localIds)
    (send : Transfer p names.transfer concrete) : Use p names concrete :=
  ⟨⟨Native.laws _,send,getRule get⟩,active,resetIn code drop,destroyIn drop⟩

theorem coverage {m : Memory} {d : Unique.Site} {y : Unique.Holding}
    (check : ∀ i : Fin m.blocks.size, m.blocks[i].isSome →
      i.val = src.root ∨ i.val = src.member ∨ i.val = d.root ∨ i.val = d.member ∨
      i.val = 2 ∨ Unique.targetOf y = some i.val) :
    Covers m src d (fun i => i = 2 ∨ Unique.targetOf y = some i) := by
  intro i b live
  obtain ⟨lt,some⟩ := Array.getElem?_eq_some_iff.mp live
  have legal := check ⟨i,lt⟩ (by change m.blocks[i].isSome; rw [some]; rfl)
  simpa only [Unique.Site.ownsBlock,or_assoc] using legal

def transferMain := cpp_select% (definition Pair.badTransferB "main")
def recoveryMain := cpp_select% (definition Pair.badRecoverB "main")

theorem transferPath : To Pair.badTransferB (initial Pair.badTransferB)
    (.live (Native.plan.code names src.id dst.id tail) [] single) := by
  let file := Native.file "transfer"
  let initA := stmt a (file "4:13") (allocate (file "4:20") (file "4:28") 12)
  let initB := stmt b (file "5:13") (null (file "5:22"))
  let after := Native.plan.code names src.id dst.id tail
  have begin : To Pair.badTransferB (initial Pair.badTransferB)
      (.live (.exec initA :: .exec initB :: after) [] ({} : Memory).enter) :=
    Segment.one rfl rfl
  have next : To Pair.badTransferB (.live (.exec initB :: after) [] (built 12))
      (.live after [] single) :=
    declare (id := "d6") (n := 6) (sc := a.registered) (mid := second 12)
      (out := second 12) (x := .null) plain _ rfl Unique.Caller.eval_null
      ⟨by decide,rfl,rfl,rfl⟩ (by change 7+3 ≤ 2^31; decide)
  exact begin.trans ((initialOwner plain "transfer" 12 Eval.lit).trans next)

theorem occupiedReceiver {k : Code} {vs : Stack} :
    To Pair.badRecoverB (.live (.exec (stmt b (Native.file "recover" "5:13")
      (allocate (Native.file "recover" "5:22") (Native.file "recover" "5:30") 7)) :: k) vs (built 15))
      (.live k vs both) :=
  declare (id := "d6") (n := 6) (sc := a.registered) (mid := second 15)
    (out := bothArg) (x := ⟨7,0⟩) recovering _ rfl
    (Dynamic.new_scalar rfl Eval.lit (by change 7 < 2^31; decide))
    ⟨by decide,rfl,rfl,rfl⟩ (by change 8+3 ≤ 2^31; decide)

theorem recoveryPath : To Pair.badRecoverB (initial Pair.badRecoverB)
    (.live (script.code names src occupied) [] both) := by
  let file := Native.file "recover"
  let initA := stmt a (file "4:13") (allocate (file "4:20") (file "4:28") 15)
  let initB := stmt b (file "5:13") (allocate (file "5:22") (file "5:30") 7)
  let after := script.code names src occupied
  have begin : To Pair.badRecoverB (initial Pair.badRecoverB)
      (.live (.exec initA :: .exec initB :: after) [] ({} : Memory).enter) :=
    Segment.one rfl rfl
  exact begin.trans ((initialOwner recovering "recover" 15 Eval.lit).trans occupiedReceiver)

theorem transferStart : Start Pair.badTransferB names concrete src dst single 2 12 none
    (Native.plan.code names src.id dst.id tail) := by
  refine ⟨⟨[.exec transferMain.fn.body,.endCall "main" .int],[],rfl⟩,transferPath,
    fun _ => issue (by decide) rfl,by decide,rfl,rfl,?_,?_,rfl,rfl,coverage (by decide +kernel)⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨2,0⟩,rfl⟩,
      Dynamic.scalar 12,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr .null,rfl⟩,trivial⟩

theorem recoveryStart : Start Pair.badRecoverB names concrete src occupied both 2 15 (some (7,7))
    (script.code names src occupied) := by
  refine ⟨⟨[.exec recoveryMain.fn.body,.endCall "main" .int],[],rfl⟩,recoveryPath,
    fun _ => issue (by decide) rfl,by decide,rfl,rfl,?_,?_,rfl,rfl,coverage (by decide +kernel)⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨2,0⟩,rfl⟩,
      Dynamic.scalar 15,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨7,0⟩,rfl⟩,
      Dynamic.scalar 7,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem transferFalse : ¬ Transfer Pair.badTransferB first.key concrete := by
  intro send
  have ops := install plain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩ rfl send
  have proof := Client.transferMain ops Native.plan rfl transferStart (by change 10+5 ≤ 2^31; decide)
  exact transferRejected proof.verified

theorem recoveryFalse : ¬ Transfer Pair.badRecoverB retry.key concrete := by
  intro send
  have ops := install recovering ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩ rfl send
  have proof := Recovery.run ops script legal recoveryStart (by decide) (by change 11+15 ≤ 2^31; decide)
  exact recoveryRejected proof.verified

theorem publicFailure :
    ¬ Spec Pair.badTransferB names concrete ∧ ¬ Spec Pair.badRecoverB names concrete :=
  ⟨fun claim => transferFalse claim.transfer, fun claim => recoveryFalse claim.transfer⟩

#print axioms linkedTransfer
#print axioms linkedRecovery
#print axioms install
#print axioms coverage
#print axioms transferPath
#print axioms occupiedReceiver
#print axioms recoveryPath
#print axioms transferStart
#print axioms recoveryStart
#print axioms transferFalse
#print axioms recoveryFalse
#print axioms publicFailure
end Owner.Bad
