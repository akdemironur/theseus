import Spec

/-! A concrete family of full vectors. Each slot gets its own allocation,
even when every payload compares equal. The caller owns the automatic
plan and vector. The witness leaves arbitrary unrelated storage to the
universal part of the claim. -/
namespace App.Witness
open Theseus Library.Mini

def site : Site := ⟨"v",5⟩
def plan : Plan := ⟨"plan",1⟩
def root (i : Nat) := 11 + 3*i
def item (xs : List Int) (i : Nat) : Item := ⟨root i, xs[i]?.getD 0⟩
def vector (xs : List Int) : Vector :=
  ⟨plan,10,List.ofFn (fun i : Fin xs.length => item xs i),xs.length⟩

def cells : Nat → Std.TreeMap Nat Value
  | 0 => ∅
  | n+1 => (cells n).insert n (.ptr ⟨root n,0⟩)

def table (n : Nat) : Block :=
  {storage := .dynamic true, size := n, ty := some ptrTy, fill := .ptr .null, cells := cells n}

def fixed (n : Nat) (b d : Int) : Array (Option Block) :=
  #[none, some (plan.header .live),
    some (fieldBlock 1 0 .int (.num (-1))),
    some (fieldBlock 1 4 .int (.num b)),
    some (fieldBlock 1 8 .int (.num d)),
    some (site.header .live),
    some (fieldBlock 5 0 (.ptr planTy) (.ptr plan.loc)),
    some (fieldBlock 5 8 tableTy (.ptr ⟨10,0⟩)),
    some (fieldBlock 5 16 .int (.num n)),
    some (fieldBlock 5 20 .int (.num n)),
    some (table n)]

def dynamicBlock (xs : List Int) (j : Nat) :=
  let x := item xs (j/3)
  if j%3 = 0 then x.header .live
  else if j%3 = 1 then fieldBlock x.root 0 .int (.num x.value)
  else fieldBlock x.root 8 (.ptr planTy) (.ptr plan.loc)

def memory (xs : List Int) (b d : Int) : Memory :=
  {blocks := fixed xs.length b d ++
     Array.ofFn (fun j : Fin (3*xs.length) => some (dynamicBlock xs j))
   scopes := [{names := [(site.id,site.loc),(plan.id,plan.loc)], owned := [5,1],
               exits := [(dtorName,.loc site.loc)]}]}

variable {xs : List Int} {i n : Nat} {b d : Int}

theorem length (xs : List Int) : (vector xs).size = xs.length := by
  simp [vector, Theseus.Library.Mini.State.size]

theorem values_eq (xs : List Int) : (vector xs).contents = xs := by
  apply List.ext_getElem
  · simp [Theseus.Library.Mini.State.contents, values, vector]
  · intro j _ _
    simp [Theseus.Library.Mini.State.contents, values, vector, item]

theorem prior (h : i < 11) :
    (memory xs b d).blocks[i]? = (fixed xs.length b d)[i]? :=
  Array.getElem?_append_left h

theorem later (h : i < 3*xs.length) :
    (memory xs b d).blocks[11+i]? = some (some (dynamicBlock xs i)) := by
  unfold memory
  dsimp only
  rw [Array.getElem?_append_right (by change 11 ≤ 11+i; omega)]
  rw [show (fixed xs.length b d).size = 11 from rfl, Nat.add_sub_cancel_left,
      Array.getElem?_ofFn, dite_eq_left h]

theorem live (h : i < xs.length) : itemAt (memory xs b d) plan (item xs i) := by
  have block (k : Nat) (hk : k < 3) :
      (memory xs b d).blocks[root i+k]? =
        some (some (dynamicBlock xs (3*i+k))) := by
    rw [root, Nat.add_assoc]
    exact later (by omega)
  have atRoot := block 0 (by decide)
  have payload := block 1 (by decide)
  have ptr := block 2 (by decide)
  simp only [dynamicBlock, show (3*i+0)/3 = i by omega, show (3*i+1)/3 = i by omega,
    show (3*i+2)/3 = i by omega, show (3*i+0)%3 = 0 by omega,
    show (3*i+1)%3 = 1 by omega, show (3*i+2)%3 = 2 by omega] at atRoot payload ptr
  exact ⟨by change 11+3*i ≠ 0; omega,atRoot,payload,ptr⟩

theorem indexed (h : i < n) : (cells n).getD i (.ptr .null) = .ptr ⟨root i,0⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cells, Std.TreeMap.getD_insert]
    by_cases eq : n = i
    · subst n; simp
    · simpa [eq] using ih (by omega)

theorem backing : tableAt (memory xs b d) (vector xs) := by
  refine ⟨by change 10 ≠ 0; decide,table xs.length,prior (by change 10 < 11; decide),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j a hit
  simp only [slots,vector,List.length_ofFn,Nat.sub_self,List.replicate_zero,List.append_nil,
    List.getElem?_map,List.getElem?_ofFn] at hit
  split at hit
  · next hj =>
    cases hit
    exact indexed hj
  · contradiction

theorem lower (x : Item) (mem : x ∈ (vector xs).items) : 11 ≤ x.root := by
  obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp mem
  simp [vector,item,root]

theorem apart (j : Nat) (hit : (vector xs).dynamic j) : 10 ≤ j := by
  rcases hit with ⟨_,rfl⟩ | ⟨x,mem,inside⟩
  · exact Nat.le_refl _
  · exact Nat.le_trans (by decide : 10 ≤ 11) (Nat.le_trans (lower _ mem) inside.1)

theorem valid : vectorAt (memory xs b d) site (vector xs) := by
  refine ⟨by decide,prior (by decide),prior (by decide),prior (by decide),?_,prior (by decide),
    backing,?_,?_,?_,?_,?_⟩
  · rw [length]
    exact prior (by decide)
  · intro x mem
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [vector, List.getElem_ofFn]
    exact live (by simpa [vector] using h)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt z
    simp only [vector, List.getElem_ofFn,Item.owns,item,root]
    omega
  · rintro ⟨x,mem,inside⟩
    have lo := lower x mem
    have hi : x.root ≤ 10 := inside.1
    omega
  · intro j hit used
    have hi : j ≤ 1+3 := used.2
    rcases hit with vectorHit | dynamicHit
    · have : 5 ≤ j := vectorHit.1
      omega
    · have := apart j dynamicHit
      omega
  · intro j obj hit
    have hi : j ≤ 5+4 := obj.2
    have := apart j hit
    omega

theorem planReady : planAt (memory xs b d) plan b d :=
  ⟨by decide,prior (by decide),prior (by decide),prior (by decide),prior (by decide)⟩

theorem ready (h : allowed xs b d) : entry (memory xs b d) site (vector xs) xs b d := by
  refine ⟨values_eq _,length _,valid,planReady,prior (by decide),rfl,?_⟩
  have hi : xs.length < 1048576 := h.2.1
  rw [length]
  simp only [memory, Array.size_append, Array.size_ofFn]
  change 11 + 3*xs.length + 9*xs.length + 28 ≤ 2147483648
  omega

theorem ordinary : caller [] :=
  ⟨fun _ _ => rfl, fun _ h => by cases h⟩

end App.Witness

namespace App
open Theseus Witness

theorem realizable : ∀ xs b d, allowed xs b d → ∃ m s q stack,
    entry m s q xs b d ∧ caller [] ∧ gather [0] stack = ([.loc s.loc],[]) :=
  fun _ _ _ h => ⟨_,_,_,[.loc site.loc], ready h,ordinary,rfl⟩

end App
