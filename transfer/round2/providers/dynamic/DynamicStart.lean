import DynamicRights
import Theseus.Framework.PublishMode

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {a : Item} {γ : GName}

theorem obtainRights (h : Ready out a) (same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (only : ∀ j ∈ shape.owned a, m.blocks.size ≤ j) :
    heap γ m ∗ emp ⊢ |==> (heap γ out ∗ ledger.bundle γ [a]) := by
  have change := heap.exchange (γ := γ) (xs := []) (W := fun _ => False) (m := m)
    (fun _ _ _ no => no.elim) h.unique h.issue (fun k hk => .inr (only _ (issued hk)))
    (fun j lt _ => same j lt) h.runtime
  change iprop(heap γ m ∗ tickets γ [] ⊢ |==> (heap γ out ∗ (tickets γ (permissions a) ∗ emp)))
  iintro H
  imod change $$ H with ⟨W,A⟩
  imodintro
  iframe

theorem create (link : Header.Linked library p) : Class.DefaultCtor p rep := by
  constructor
  intro i n id ty room m sc rest γ k scopes size zero rt keep _
  subst n
  let a : Item := ⟨id,m.blocks.size,none⟩
  let dst : Destination := ⟨shape.name,id,pendingField.id,shape.dtor,.int,m.blocks.size,sc,rest⟩
  let reservedMem : Memory := ⟨m.blocks.push (some dst.reserved),dst.named :: rest⟩
  let post := dst.published reservedMem (.ptr .null) 1
  change m.blocks.size + 3 ≤ 2^31 at room
  have nz : m.blocks.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  have reserved : dst.Reserved reservedMem := by
    refine ⟨nz,rfl,by simp [reservedMem,dst],?_⟩
    simpa [reservedMem,Memory.constantFloor,Destination.named,dst,scopes] using rt
  have count : reservedMem.blocks.size = m.blocks.size + 1 := Array.size_push _
  have space : reservedMem.blocks.size + 2 ≤ 2^31 := by omega
  have publish : dst.Publish p shape.ctor i [] reservedMem reservedMem (.ptr .null) 1 k [] := by
    cpp_publish link reserved using Arg.none spending 0
  have reserve : m.reserveLocal dst.binding = .ok (reservedMem,dst.loc) := by
    have limit : ¬2147483648 ≤ m.blocks.size := by omega
    simp [Memory.reserveLocal,Memory.reserve,scopes,limit]
    rfl
  have run : To p (.live (.exec (.seq [.decl dst.binding (.construct i shape.ctor [])]) :: k) [] m)
      (.live k [] post) := by
    refine Arguments.seq.trans ?_
    refine To.step (u := .live (.eval (.construct i shape.ctor []) ::
      .initLocal i dst.binding dst.loc :: k) [] reservedMem) ?_ rfl ?_
    · change [startLocal dst.binding (.construct i shape.ctor []) k [] m] = _
      simp only [startLocal,reserve]
      rfl
    have ordinary : ctorCode i shape.ctor [] = [.construct i shape.ctor []] := by simp [ctorCode,shape]
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro u step
    cases step with
    | construct => simp only [List.zipIdx_nil,ordinary]; exact publish
    | ctorOrder _ _ order =>
      obtain rfl := List.Perm.eq_nil order
      rw [ordinary]
      exact publish
  have same : ∀ j, j < m.blocks.size → post.blocks[j]? = m.blocks[j]? := by
    intro j lt
    exact (dst.other (m := reservedMem) (by omega) (Nat.ne_of_lt lt)).trans
      (by simp [reservedMem,Array.getElem?_push,Nat.ne_of_lt lt])
  have now : post.constantFloor = none := reserved.publishedRuntime _ _
  have live : Ready post a := by
    refine ⟨⟨nz,Nat.lt_succ_self _,?_,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,
      rfl,rfl,rfl,rfl,trivial,now⟩⟩,(same 0 (Nat.pos_of_ne_zero nz)).trans zero,?_⟩
    · have eq : dst.site reservedMem = site a := by simp [Destination.site,count,dst,site,a]
      have active := reserved.publishedHeader (.ptr .null) 1
      rw [eq] at active
      exact active
    · have cell := dst.publishedField reservedMem (.ptr .null) 1
      rw [count] at cell
      exact cell
    · intro j x impossible
      cases impossible
  have rights := obtainRights (γ := γ) live same (by simp [Class.Shape.owned,shape,a])
  have item : a = ⟨id,m.blocks.size,shape.initial m.blocks.size⟩ := rfl
  unfold ledger at rights
  rw [item] at rights
  refine Rule.lift (exit := .fall) (out := post) run ?_
  iintro H
  imod rights $$ H with ⟨W,A⟩
  imodintro
  iframe W
  isplitl []
  rotate_left
  · iexact A
  ipureintro
  have total : post.blocks.size = m.blocks.size + 3 := by unfold post; rw [
    Destination.publishedSize,count]
  refine ⟨rfl,rfl,?_,now,?_,total,fun j lt _ => same j lt,?_,?_⟩
  · simp only [post,Destination.published,Destination.registered,Memory.schedule,Destination.named,
      Destination.loc,dst,keep,List.erase_cons_head]
    rfl
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact live
  · rintro j ⟨_,mem,_⟩
    cases mem
  · intro j b ge alive
    have bound := (Array.getElem?_eq_some_iff.mp alive).choose
    have retired : post.blocks[m.blocks.size+2]? = some none := by
      simp only [post,Destination.published,Object.holes,
        Array.getElem?_push,Array.size_push,Array.size_setIfInBounds,count,↓reduceIte]
    have old : j ≠ m.blocks.size+2 := by rintro rfl; cases alive.symm.trans retired
    apply owned.mpr
    exact inside.mpr (.inl (show j = m.blocks.size ∨ j = m.blocks.size+1 by omega))

end Transfer.Dynamic
