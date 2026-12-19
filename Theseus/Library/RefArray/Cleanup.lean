import Theseus.Library.RefArray.Restoration

/-! Leaving the enclosing scope can require explicit destruction of
the pointer array before an earlier scheduled object. If there is no
earlier exit action, scalar storage expires with the scope instead. -/
namespace Theseus.Library.RefArray.Local
open Logic Logic.Indexed

structure Earlier (f : Local) : Prop where
  owned : ∀ j ∈ f.data.scope.owned, j < f.extent
  exits : ∀ e ∈ f.data.scope.exits, ∃ j < f.extent, e.2 = .loc ⟨j,0⟩

def scheduled (f : Local) : Scope := {f.named with
  names := (f.name,⟨f.extent+1,0⟩) :: f.named.names
  owned := (f.extent+1) :: f.named.owned
  exits := ("",.loc ⟨f.extent+1,0⟩) :: f.data.scope.exits}

def active (m : Memory) (j : Nat) :=
  m.blocks[j]?.join.any (fun b => b.phase != .ended || b.owedAt.isSome)

def usable (m : Memory) (e : String × Value) :=
  match e.2 with
  | .loc a => active m a.block
  | _ => false

def pending (f : Local) := f.data.scope.exits.filter (usable f.data.before)
def earlier (f : Local) := f.data.scope.owned.filter (active f.data.before)

variable {f : Local} {d : Template} {b : Block} {n : Nat}
  {p : Program} {k : Code} {vs : Stack}

theorem Earlier.scopes (h : Earlier f) :
    (f.after d b).scopes = f.scheduled :: f.data.rest := by
  have keep : f.data.scope.exits.filter (·.2 != .loc ⟨f.extent+1,0⟩) = f.data.scope.exits := by
    apply List.filter_eq_self.mpr
    intro e mem
    obtain ⟨j,lt,eq⟩ := h.exits e mem
    rw [eq]
    change (!(j == f.extent+1 && true)) = true
    simp [show j ≠ f.extent+1 by omega]
  simp only [after,PointerAggregate.Frame.after,PointerAggregate.Frame.site,
    LocalAggregate.Site.scheduled,Memory.schedule,LocalAggregate.Site.named,
    LocalAggregate.Site.loc,frame_size,scheduled]
  change ({f.named with
    names := (f.name,⟨f.extent+1,0⟩) :: f.named.names
    owned := (f.extent+1) :: ((f.extent+1)::f.named.owned).erase (f.extent+1)
    exits := ("",.loc ⟨f.extent+1,0⟩) :: f.data.scope.exits.filter
      (·.2 != .loc ⟨f.extent+1,0⟩)}) :: f.data.rest = _
  rw [keep]
  simp

theorem Earlier.actions (h : Earlier f) (live : b.phase = .live) :
    (Method.padded (f.after d b) n).actions = ("",.loc (f.site d).loc) ::
      Memory.interleaveExits (f.extent :: f.earlier) f.pending := by
  let m := Method.padded (f.after d b) n
  have same : ∀ j, j < f.extent → active m j = active f.data.before j := by
    intro j lt
    have bound : j < (f.after d b).blocks.size := by rw [size]; omega
    unfold active
    rw [show m.blocks[j]? = _ from (Object.holes_at bound n).trans (prior lt)]
    rfl
  have owned : f.data.scope.owned.filter (active m) = f.earlier := by
    exact List.filter_congr (fun j mem => same j (h.owned _ mem))
  have exits : f.data.scope.exits.filter (usable m) = f.pending := by
    apply List.filter_congr
    intro e mem
    obtain ⟨j,lt,eq⟩ := h.exits e mem
    simp [usable,eq,same j lt]
  have root : active m (f.extent+1) = true := by
    have cur := PointerAggregate.Frame.header (f := f.frame b) (d := d.aggregate)
      (a := f.data.addr) (scopes := (f.after d b).scopes) (count := n)
    rw [frame_size] at cur
    unfold active
    rw [show m.blocks[f.extent+1]? = _ from cur]
    rfl
  have arr : active m f.extent = true := by
    have lt : f.extent < (f.after d b).blocks.size := by rw [size]; omega
    unfold active
    rw [show m.blocks[f.extent]? = _ from (Object.holes_at lt n).trans bufferAt,Option.join_some]
    simp [live,show (Phase.live != Phase.ended) = true by rfl]
  have sc : m.scopes = f.scheduled :: f.data.rest := h.scopes
  have formula : m.actions = Memory.interleaveExits
      (f.scheduled.owned.filter (active m)) (f.scheduled.exits.filter (usable m)) := by
    unfold Memory.actions
    rw [sc]
    rfl
  have eq : (Value.loc ⟨f.extent+1,0⟩ == Value.loc ⟨f.extent+1,0⟩) = true := by
    change (f.extent+1 == f.extent+1 && true) = true; simp
  have use : usable m ("",.loc ⟨f.extent+1,0⟩) = true := root
  change m.actions = _
  rw [formula]
  simp [scheduled,named,root,arr,use,owned,exits,Memory.interleaveExits,eq,site]

def tail (f : Local) (k : Code) :=
  (Memory.interleaveExits (f.extent :: f.earlier) f.pending).map
    (fun a => Instr.destroy a.1 a.2) ++ .expire :: k

theorem Earlier.leave (h : Earlier f) (live : b.phase = .live) :
    To p (.live (.leave :: k) vs (Method.padded (f.after d b) n))
      (.live (f.tail k) vs (f.released d b n)) := by
  refine To.step (u := .live (.destroy "" (.loc (f.site d).loc) :: f.tail k) vs
    (Method.padded (f.after d b) n)) ?_ rfl close
  change [State.live (cleanupCode _ ++ k) vs _] = _
  simp [cleanupCode,h.actions live,tail]

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

theorem collect {γ : GName} (rt : f.data.before.constantFloor = none) :
    heap γ (Method.padded (f.after d b) n) ∗ tickets γ (f.entries d) ⊢ |==>
      heap γ (f.released d b n) := by
  refine Batch.retire ?_
  intro k e h ne
  obtain ⟨c,current⟩ := h.present
  have change : Changes (f.after d b) (Method.padded (f.after d b) n) n (fun _ => False) :=
    Changes.holes _ _ _
  have lt : k.1 < (f.after d b).blocks.size := by
    apply Nat.lt_of_not_ge; intro ge
    have gone := change.retired _ ge (Array.getElem?_eq_some_iff.mp current).choose
    cases gone.symm.trans current
  have earlier := h.transport (Object.holes_at lt n).symm (runtime rt)
  have le : k.1 ≤ f.extent := Nat.le_of_not_gt (fun gt => ne (covers _ _ earlier gt))
  refine earlier.transport ?_ (runtime (d := d) (b := b) rt)
  rcases Nat.lt_or_eq_of_le le with old|eq
  · have small : k.1 < (f.data.blocks.push (some b)).size :=
      by rw [Array.size_push]; exact Nat.lt_succ_of_lt old
    rw [prior old]
    refine (Object.holes_at small (n+2)).trans ?_
    unfold extent at old
    simp [Array.getElem?_push,Nat.ne_of_lt old]
  · rw [eq,bufferAt]; exact present

theorem discharge {α : Type} {E : Element α} {V : View α} {γ : GName} {xs : List α}
    (setup : Setup p d V E) (nz : f.extent ≠ 0) (rt : f.data.before.constantFloor = none)
    (length : xs.length = d.capacity) (kind : b.storage = .auto)
    (type : b.ty = some d.ptr) (extent : b.size = d.capacity) :
    heap γ (Method.padded (f.after d b) n) ∗ V.own γ (f.site d) E xs ∗ f.receipt γ d ⊢ |==>
      heap γ (f.returned d b n) := by
  have alloc : Allocation (f.released d b n) f.extent b .auto d.ptr
      (xs.map E.pointer).length :=
    ⟨nz,present,kind,type,by rw [List.length_map,length,extent]⟩
  have step := retire_region (γ := γ) (g := 0) alloc
    (Dynamic.released_at present) (fun k ne => Dynamic.released_other _ ne)
    (show (Dynamic.released (f.released d b n) f.extent).constantFloor = none from
      runtime (d := d) (b := b) rt)
  rw [retire,List.length_map,length] at step
  change iprop(heap γ (f.released d b n) ∗ owner γ f.extent .auto d.ptr d.capacity ∗
    region γ f.data.addr 0 d.ptr (xs.map E.pointer) ⊢ |==> heap γ (f.returned d b n)) at step
  rw [setup.borrow]
  unfold receipt
  iintro ⟨W,H,O,T⟩
  imod collect rt $$ [$W $T] with W
  iapply step $$ [$W $O $H]

end
end Theseus.Library.RefArray.Local
