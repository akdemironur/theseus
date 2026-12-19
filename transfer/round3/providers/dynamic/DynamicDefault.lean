import DynamicCtor

noncomputable section
namespace Transfer.Dynamic.FreshSite
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {f : FreshSite} {j : Nat}

theorem same (lt : j < f.bs.size) : f.after.blocks[j]? = f.bs[j]? := by
  simp only [after,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem finished (z : f.before.blocks[0]? = some none) (rt : f.before.constantFloor = none) :
    Live f.after f.item := by
  have nz : 0 < f.bs.size := (Array.getElem?_eq_some_iff.mp z).choose
  refine ⟨(same nz).trans z,rt,Nat.ne_of_gt nz,trivial,?_,?_,?_,?_,?_⟩
  · simp only [after,item,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  · simp only [after,item,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  · simp only [after,item,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  · intro _ _ eq; cases eq
  · intro _ _ eq; cases eq

theorem fresh (mem : owns f.item j) : f.bs.size ≤ j := by
  rcases mem with rfl|rfl|rfl|l|r
  · exact Nat.le_refl _
  · exact Nat.le_succ _
  · exact Nat.le_add_right _ _
  · cases l
  · cases r

theorem patch (h : Live f.after f.item) : Patch ledger.book [] [f.item] f.before f.after 4 := by
  refine ⟨?_,by simp [after,before],fun _ lt _ => same lt,?_,?_⟩
  · intro a mem
    cases List.mem_singleton.mp mem
    exact h
  · rintro _ ⟨_,empty,_⟩
    cases empty
  · intro j b ge pres
    change f.bs.size ≤ j at ge
    have lt := (Array.getElem?_eq_some_iff.mp pres).choose
    simp [after] at lt
    rw [ledger_mem]
    by_cases head : j = f.bs.size
    · exact .inl head
    by_cases l : j = f.bs.size+1
    · exact .inr (.inl l)
    by_cases r : j = f.bs.size+2
    · exact .inr (.inr (.inl r))
    have hole : j = f.bs.size+3 := by omega
    subst j
    simp only [after,Array.getElem?_push,Array.size_push,↓reduceIte] at pres
    cases pres

theorem registered (exits : f.sc.exits.filter (·.2 != .loc f.addr) = f.sc.exits) :
    f.after.scopes = ledger.extend f.item f.sc :: f.rest := by
  unfold after
  simp only [Memory.schedule,exits,named]
  simp [addr,loc]
  rfl

theorem build (link : Header.Linked library p) : Class.DefaultCtor p view := by
  constructor
  intro i n id ty room m sc rest γ k scopes size z rt exits _
  subst n
  cases m with
  | mk bs all =>
    dsimp only at scopes
    subst all
    let f : FreshSite := ⟨id,bs,sc,rest⟩
    have nz : f.bs.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp z).choose
    apply Rule.lift (exit := .fall) (out := f.after) (word := [])
      (construct (f := f) nz rt link ty room k [])
    have h : Live f.after f.item := finished z rt
    iintro H
    imod grant (m := ⟨bs,sc :: rest⟩) (γ := γ) h (fun _ => fresh (f := f))
      (fun _ => same (f := f)) $$ H with ⟨W,R⟩
    imodintro
    iframe W
    isplitl []
    · ipureintro
      exact ⟨rfl,rfl,registered (f := f) exits,h.rt,patch h⟩
    unfold item
    iexact R
end Transfer.Dynamic.FreshSite
