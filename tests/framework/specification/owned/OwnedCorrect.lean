import OwnedProgram
import UniqueContract

/-! Interpret the checked allocation projection at the independently supplied
    contract. The history hypothesis is unnecessary for the raw execution law. -/
namespace TransferCheck
open Theseus Logic Framework.SpecCheck AllocationTrace Library.Unique

theorem legalStart {i : Input} (admitted : transfer.Legal i) : i = start := by
  rcases i with ⟨n,k⟩
  have value : n = 42 := admitted.1
  have slots : k = 1 := admitted.2.1.1
  subst n k
  rfl

theorem projected {i : Input} {w : List Event} {o : Outcome} (admitted : transfer.Legal i)
    (path : Projection source.program .all (initial source.program) w (.final o)) :
    o = .normal (source.result done) ∧ source.history done w ∧
    transfer.Allows i done ∧ transfer.observe i done ∧ source.Actual i done := by
  obtain rfl := legalStart admitted
  obtain ⟨rfl,j,_,rfl⟩ := allHistories path
  refine ⟨rfl,⟨j,rfl⟩,⟨admitted,?_,rfl,rfl⟩,⟨rfl,rfl⟩,entryA,_,⟨j,rfl⟩,path⟩
  exact ⟨by unfold Fits done; decide,fun _ => by decide⟩

theorem uniqueReply {y : Reply} {i : Input} (actual : source.Actual i y) : y = done := by
  obtain ⟨_,w,history,path⟩ := actual
  obtain ⟨value,j,_,word⟩ := allHistories path
  have code : y.code = 42 := Outcome.normal.inj value
  have reclaimed : y.reclaimed = true := by
    obtain ⟨a,h⟩ := history
    cases status : y.reclaimed with
    | true => rfl
    | false => simp [word,status] at h
  cases y
  simp_all only [done]

theorem correct : Correct source transfer := by
  intro i y legal actual
  rw [legalStart legal,uniqueReply actual]
  exact ⟨rfl,rfl⟩

theorem observed (i : Input) (y : Reply) (legal : transfer.Legal i) (actual : source.Actual i y) :
    transfer.Allows i y ∧ transfer.observe i y := by
  have eq := uniqueReply actual
  obtain ⟨_,w,_,path⟩ := actual
  have proof := (projected legal path).2.2
  rw [eq]
  exact ⟨proof.1,proof.2.1⟩

theorem noLeak : ¬ source.Actual start leak := by
  intro actual
  have wrong : false = true := congrArg Reply.reclaimed (uniqueReply actual)
  cases wrong

theorem wrongOwner {j k : Nat} {o : Outcome} (different : j ≠ k) :
    ¬ Projection source.program .all (initial source.program)
      [.acquire ⟨j,false,1⟩,.release ⟨k,false,1⟩,.boundary []] (.final o) := by
  intro path
  obtain ⟨_,a,_,h⟩ := allHistories path
  simp at h
  exact different (h.1.trans h.2.symm)

theorem stillLive {j : Nat} {o : Outcome} :
    ¬ Projection source.program .all (initial source.program)
      [.acquire ⟨j,false,1⟩,.boundary [⟨j,false,1⟩]] (.final o) := by
  intro path
  obtain ⟨_,a,_,h⟩ := allHistories path
  simp at h

#print axioms legalStart
#print axioms projected
#print axioms uniqueReply
#print axioms correct
#print axioms observed
#print axioms noLeak
#print axioms wrongOwner
#print axioms stillLive
end TransferCheck
