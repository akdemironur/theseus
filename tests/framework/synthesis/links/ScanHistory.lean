import Theseus.Applications.Seek.Traversal

/-! For each advance, put the value just inspected on the front of
the visited prefix. Recover source order to prove the absolute answer
and the exact residual list, including duplicates and an early hit. -/
namespace Theseus.Tests.Skipped
open Library.Search Applications.Seek.Operations

def Restore := ∀ xs : List Int,
  xs.foldl (fun past x => x :: past) [] = xs.reverse

def Past (key : Int) (i : Nat) (xs : List Int) (a : Position) : Prop :=
  ∃ seen : List Int, a.1 = i + seen.length ∧ key ∉ seen ∧
    xs = seen.foldl (fun acc x => x :: acc) [] ++ a.2

variable {key x : Int} {i j : Nat} {xs ys : List Int} {a : Position}

theorem initial (key : Int) (i : Nat) (xs : List Int) : Past key i xs (i,xs) :=
  ⟨[],rfl,by simp,rfl⟩

theorem push (restore : Restore) (old : Past key i xs (j,x::ys)) (miss : x ≠ key) :
    Past key i xs (j+1,ys) := by
  obtain ⟨seen,pos,absent,full⟩ := old
  refine ⟨x::seen,?_,by simp [Ne.symm miss,absent],?_⟩
  · exact congrArg Nat.succ pos
  · rw [restore] at full ⊢
    rw [List.reverse_cons,List.append_assoc]
    exact full

theorem skip (l : List Int) (absent : key ∉ l) :
    answer key (i,l ++ ys) = answer key (i+l.length,ys) := by
  induction l generalizing i with
  | nil => rfl
  | cons y l ih =>
    have miss : y ≠ key := fun h => absent (h ▸ List.mem_cons_self ..)
    have tail : key ∉ l := fun h => absent (List.mem_cons_of_mem y h)
    have step : answer key (i,y::(l++ys)) = answer key (i+1,l++ys) := by
      simp only [answer,seek,miss,↓reduceIte,List.drop_succ_cons,Prod.mk.injEq,and_true]
      omega
    rw [List.cons_append,step,ih tail,List.length_cons]
    rw [show i+1+l.length = i+(l.length+1) by omega]

theorem account (restore : Restore) (record : Past key i xs a) :
    answer key (i,xs) = answer key a := by
  obtain ⟨seen,whereAt,absent,full⟩ := record
  rw [full,restore,skip seen.reverse (by simpa using absent),List.length_reverse,← whereAt]

theorem wrongOrder :
    ¬ ∀ seen : List Int, seen.foldl (fun acc x => x :: acc) [] = seen := by
  intro claimed
  exact (by decide : [7,3] ≠ ([3,7] : List Int)) (claimed [3,7])

theorem crossed :
    ¬ Past 7 1 [3,7] (3,[]) := by
  rintro ⟨_ | ⟨x,_ | ⟨y,_|⟨z,zs⟩⟩⟩,pos,absent,full⟩
  all_goals simp [List.foldl] at pos full
  · exact absent (by simp [full.2])
  · omega

end Theseus.Tests.Skipped
