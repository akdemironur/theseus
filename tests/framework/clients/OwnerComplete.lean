import OwnerRecovery
import OwnerInstall

/-! Install the open recovery client against the real executable.
    Sizes include the reserved null block and every retired slot. -/
namespace Owner.Install
open Theseus Theseus.Logic Owner.Provider Owner.Client

def script : Recovery.Script :=
  let atPos := Native.file "recover"
  ⟨Native.first,⟨atPos "7:3",atPos "7:18"⟩,Native.retry,
    ⟨atPos "9:3",atPos "9:18"⟩,atPos "9:26",atPos "10:10",atPos "10:11",18⟩

theorem legal : Recovery.Legal script := ⟨rfl,rfl,rfl⟩

theorem source (k : Code) :
    Native.rest Native.recoverMain.fn k =
      .exec (script.first.stmt names src.id occupied.id) ::
      .exec (script.clear.clear names occupied.id) ::
      .exec (script.retry.stmt names src.id occupied.id) ::
      .exec (script.replace.put names occupied.id script.lit script.n) ::
      .exec (Client.read names occupied.id script.deref script.get) :: k := rfl

theorem recovered : Complete Pair.clientRecoverB 18 26
    ([.entered ⟨⟨14,0⟩,0,names.destroy⟩] ++ disposed names src occupied) := by
  have startup := bothStart
  rw [source] at startup
  exact Recovery.run recoverOps script legal startup (by decide) (by change 11 + 15 ≤ 2^31; decide)

theorem recoverVerified : VerifiedMain Pair.clientRecoverB (· = 18) (fun _ => False) :=
  recovered.verified

/-- The normal observation includes every destructor, in order.
    The local owner inside reset is destroyed before either handle. -/
theorem exactHistory :
    disposed names src dst = [.entered ⟨⟨6,0⟩,0,names.destroy⟩,
      .entered ⟨⟨1,0⟩,0,names.destroy⟩] ∧
    Recovery.event names both ++ disposed names src occupied =
      [.entered ⟨⟨14,0⟩,0,names.destroy⟩,.entered ⟨⟨6,0⟩,0,names.destroy⟩,
        .entered ⟨⟨1,0⟩,0,names.destroy⟩] := ⟨rfl,rfl⟩

theorem rejectSwap : Recovery.event names both ++ disposed names src occupied ≠
    disposed names src occupied ++ Recovery.event names both := by
  intro wrong
  have head := congrArg List.head? wrong
  cases head

#print axioms source
#print axioms recovered
#print axioms recoverVerified
#print axioms exactHistory
#print axioms rejectSwap

end Owner.Install
