import DynamicState

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

def asset : Hold → Batch
  | none => []
  | some (j,x) => [(ownerKey j,.owner (.dynamic false) .int 1),(cellKey (loc j),.cell 0 .int .live (.num x))]

def account (s : Item) : Batch :=
  [(ownerKey s.root,.owner .auto (.record shape.name) 1),
   (ownerKey (s.root+1),.owner .member (.ptr .int) 1),
   (cellKey (loc (s.root+1)),.cell 0 (.ptr .int) .live (value s.model.1)),
   (ownerKey (s.root+2),.owner .member (.ptr .int) 1),
   (cellKey (loc (s.root+2)),.cell 0 (.ptr .int) .live (value s.model.2))] ++
  (asset s.model.1 ++ asset s.model.2)

def view : Class.Realization shape where
  resource γ s := tickets γ (account s)
  valid := Live
  active h := ⟨_,h.root,rfl⟩
  present h w := by
    obtain ⟨b,hb,_⟩ := h.present (owned.mp w)
    exact ⟨b,hb⟩
  keep h same := h.keep (fun _ mem => same _ (owned.mpr mem))

abbrev ledger := Class.table view
variable {s dst : Item} {m out : Memory} {r j : Nat} {q : Hold} {k : Key} {e : Entry} {γ : GName}

theorem ledger_mem : ledger.book.owns [s] j ↔ owns s j := by
  change (∃ t ∈ [s], j ∈ shape.owned t) ↔ _
  simp only [List.mem_singleton,exists_eq_left,owned]

theorem asset_mem : k ∈ (asset q).map Prod.fst ↔
    ref q = some k.1 ∧ (k.2 = 0 ∨ k.2 = 1) := by
  rcases q with _|⟨j,y⟩ <;> rcases k with ⟨i,n⟩ <;>
    simp [asset,ref,cellKey,loc,ownerKey,eq_comm,and_or_left]

theorem Live.keys (h : Live m s) : k ∈ (account s).map Prod.fst ↔
    owns s k.1 ∧ (k.2 = 0 ∨ k.2 = 1 ∧ k.1 ≠ s.root) := by
  cases k with
  | mk j x =>
    simp only [account,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,asset_mem,cellKey,loc,ownerKey,Prod.mk.injEq,owns]
    have prior : ref s.model.1 = some j → s.root + 2 < j := fun eq => (h.lower.data eq).1
    have post : ref s.model.2 = some j → s.root + 2 < j := fun eq => (h.upper.data eq).1
    grind

theorem Saved.ticket (h : Saved m r q) (rt : m.constantFloor = none) (mem : (k,e) ∈ asset q) :
    Valid m k e := by
  rcases q with _ | ⟨j,x⟩
  · contradiction
  obtain ⟨gt,pres⟩ := h j x rfl
  simp only [asset,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation ⟨by omega,pres,rfl,rfl,rfl⟩
  · exact .element ⟨show j ≠ 0 by omega,pres,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩

theorem Live.checked (h : Live m s) : ∀ k e, (k,e) ∈ account s → Valid m k e := by
  intro k e mem
  simp only [account,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(left|right)
  · exact .allocation ⟨h.nz,h.root,rfl,rfl,rfl⟩
  · exact .allocation ⟨Nat.succ_ne_zero _,h.left,rfl,rfl,rfl⟩
  · exact .element h.first.cell
  · exact .allocation ⟨Nat.succ_ne_zero _,h.right,rfl,rfl,rfl⟩
  · exact .element h.last.cell
  · exact h.lower.ticket h.rt left
  · exact h.upper.ticket h.rt right

theorem Live.unique (h : Live m s) : ((account s).map Prod.fst).Nodup := by
  have before := h.lower
  have after := h.upper
  have order := h.form
  unfold account
  generalize s.model = z at before after order ⊢
  rcases z with ⟨_|⟨j,x⟩,_|⟨l,y⟩⟩ <;>
    simp [Saved,List.nodup_cons,legal,asset,ownerKey,cellKey,loc] at before after order ⊢ <;> omega

theorem Live.covers (h : Live m s) : Covers m (account s) (owns s) := by
  intro k e valid own
  refine h.keys.mpr ⟨own,?_⟩
  by_cases eq : k.1 = s.root
  · rw [valid.record eq h.root rfl]; exact .inl rfl
  obtain ⟨_,pres,one⟩ := h.present own
  rcases valid.single rfl pres one with hk|hk
  · left; exact congrArg Prod.snd hk
  · right; exact ⟨congrArg Prod.snd hk,eq⟩

theorem exchange (h : Live m s) (after : Live out dst)
    (source : ∀ j, owns dst j → owns s j ∨ m.blocks.size ≤ j)
    (idle : ∀ j, j < m.blocks.size → ¬ owns s j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ ledger.bundle γ [s] ⊢ |==> (heap γ out ∗ ledger.bundle γ [dst]) := by
  have update := heap.exchange (γ := γ) h.covers after.unique after.checked
    (fun _ hk => source _ (after.keys.mp hk).1) idle after.rt
  change heap γ m ∗ (tickets γ (account s) ∗ emp) ⊢ |==> (heap γ out ∗ tickets γ (account dst) ∗ emp)
  iintro ⟨W,H,-⟩
  imod update $$ [$W $H] with ⟨W,Y⟩
  imodintro
  iframe

theorem grant (after : Live out dst)
    (source : ∀ j, owns dst j → m.blocks.size ≤ j)
    (idle : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ emp ⊢ |==> (heap γ out ∗ ledger.bundle γ [dst]) := by
  have update := heap.exchange (γ := γ) (xs := []) (m := m) (W := fun _ => False)
    (fun _ _ _ h => False.elim h) after.unique after.checked
    (fun _ hk => Or.inr (source _ (after.keys.mp hk).1)) (fun j lt _ => idle j lt) after.rt
  change heap γ m ∗ emp ⊢ |==> (heap γ out ∗ tickets γ (account dst) ∗ emp)
  simp only [tickets] at update
  iintro H
  imod update $$ H with ⟨W,Y⟩
  imodintro
  iframe

theorem paddedPatch (h : Live m s) (n : Nat) : Patch ledger.book [s] [s] m (padded m n) n := by
  have same : ∀ j, j < m.blocks.size → (padded m n).blocks[j]? = m.blocks[j]? :=
    fun _ lt => Object.holes_at lt n
  have zero := (same 0 (Array.getElem?_eq_some_iff.mp h.zero).choose).trans h.zero
  refine ⟨?_,Object.holes_size _ _,fun j lt _ => same j lt,fun _ h => .inl h,?_⟩
  · rintro a ha
    cases List.mem_singleton.mp ha
    exact h.keep (fun _ own => same _ (h.lt own)) zero h.rt
  · intro j b ge pres
    have lt := (Array.getElem?_eq_some_iff.mp pres).choose
    have holes := (Changes.holes m n (fun _ => False)).retired j ge lt
    cases pres.symm.trans holes

end Transfer.Dynamic
