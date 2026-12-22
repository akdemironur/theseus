import StrideInstall

/-! Reconstruct the execution-order log of cursor writes from newest-first
    pairs of integer values. Each pair is checked against the live slot at
    its source store. This is the source of the call's frame property. -/
namespace Theseus.Tests.StrideHistory
open Logic Logic.Indexed PropagationStride InferStride

def Restore := ∀ xs : List (Int × Int),
  xs.foldl (fun acc update => update :: acc) [] = xs.reverse

inductive Writes (d : Domain) (m : Memory) : List (Int × Int) → Memory → Prop
  | start : Writes d m [] m
  | add {u b x xs} (past : Writes d m xs u)
      (read : Slot u d.cursor b d.generation .int .live (.num x)) :
      Writes d m (xs ++ [(x,x+3)]) (put u d.cursor b (.num (x+3)))

def Logged (d : Domain) (n : Nat) (m out : Memory) :=
  ∃ past : List (Int × Int), past.length = n ∧
    Writes d m (past.foldl (fun acc update => update :: acc) []) out

variable {m out : Memory} {d : Domain} {n : Nat} {b : Block} {x : Int}

theorem append (order : Restore) (old : Logged d n m out)
    (cursor : Slot out d.cursor b d.generation .int .live (.num x)) :
    Logged d (n+1) m (put out d.cursor b (.num (x+3))) := by
  obtain ⟨past,rfl,prior⟩ := old
  refine ⟨(x,x+3)::past,rfl,?_⟩
  rw [order] at prior ⊢
  rw [List.reverse_cons]
  exact prior.add cursor

theorem frame {xs} (w : Writes d m xs out) : Frame d m out := by
  induction w with
  | start => exact ⟨Changes.refl _ _,fun _ _ _ h => h⟩
  | add _ stored before =>
    exact ⟨before.write.trans (Changes.write stored _ rfl),
      fun j e ne ok => stored.preserves _ j e ne (before.others j e ne ok)⟩

def ordered (order : Restore) : Ledger where
  valid := Logged
  start := fun _ => ⟨[],rfl,.start⟩
  next := fun old slot _ => append order old slot
  finish := by
    rintro d n m out ⟨_,_,proof⟩
    exact frame proof

theorem wrongOrder : ¬ ∀ xs : List (Int × Int),
    xs.foldl (fun acc update => update :: acc) [] = xs := by
  intro wrong
  exact (by decide : [(5,8),(2,5)] ≠ ([(2,5),(5,8)] : List (Int × Int)))
    (wrong [(2,5),(5,8)])

#print axioms frame
#print axioms wrongOrder
end Theseus.Tests.StrideHistory
