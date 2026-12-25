import Theseus.Evaluation

namespace Theseus

def nextStage (tree : CallTree) (saved : CallResults) (k : Code) (vs : Stack) (m : Memory) :
    List CallStage → State
  | [] =>
    match (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) with
    | some vals => .live (tree.replay vals ++ k) vs m
    | none => invalid "missing call tree result"
  | .start slot e :: todo => .live (.eval e :: .saveCall tree slot todo saved :: k) vs m
  | .parent slot i f :: todo =>
    match saved.lookup slot with
    | some v =>
      let cmd := match f with
        | .invoke fn => Instr.invoke i fn [0]
        | .convert kind => .cast i kind
      .live (cmd :: .saveCall tree slot todo saved :: k) (v :: vs) m
    | none => invalid "missing argument result"

theorem callPlan_iff :
    CallPlan tree saved k vs m todo s ↔ nextStage tree saved k vs m todo = s := by
  constructor
  · intro h
    cases h with
    | start => rfl
    | parent h | convert h | replay h | missing h | incomplete h => simp [nextStage, h]
  · rintro rfl
    rcases todo with _ | ⟨(⟨slot, e⟩ | ⟨slot, i, f⟩), todo⟩
    · cases h : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) <;>
        simp only [nextStage, h]
      · exact .incomplete h
      · exact .replay h
    · exact .start
    · cases h : saved.lookup slot <;> simp only [nextStage, h]
      · exact .missing h
      · cases f
        · exact .parent h
        · exact .convert h

def saveCall (tree : CallTree) (slot : Nat) (todo : List CallStage)
    (saved : CallResults) (k : Code) (m : Memory) : Stack → State
  | [] => invalid "missing call result"
  | v :: vs => nextStage tree ((slot, v) :: saved) k vs m todo

theorem saveCall_iff :
    SaveCall tree slot todo saved k m vs out ↔ saveCall tree slot todo saved k m vs = out := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | result h => exact callPlan_iff.mp h
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons => exact .result (callPlan_iff.mpr rfl)

end Theseus
