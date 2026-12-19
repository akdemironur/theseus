import Theseus.Library.Ring.CountRules
import Theseus.Library.Ring.Links
import Theseus.Logic.Batch

/-! Exercise the spatial count view at a reachable call in the imported
window client. Recover the object and its fields by lookup, without
choosing storage identities in the client. -/
noncomputable section
namespace Theseus.Library.Ring.Example
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

private def advance (p : Program) : Nat → State → State
  | 0,s => s
  | n+1,s => match step p s with
    | some (_,t) => advance p n t
    | none => s

private theorem path (p : Program) (n : Nat) (s : State) :
    Reaches p .all s (advance p n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    rw [advance]
    split
    · exact .cons (step_sound (by assumption)) (ih _)
    · exact .refl

private def start := advance window 111 (initial window)
private def field? (m : Memory) (b : Block) (id : String) (n : Nat) :
    Option { a : Addr // Counts.binding b id a ∧
      ∃ c, Slot m a c 0 .ulong .live (.num n) } := do
  match hf : b.fields.find? (·.id == id) with
  | none => none
  | some f =>
    match hd : f.binding with
    | none => none
    | some a =>
      match hc : m.blocks[a.block]? with
      | some (some c) =>
        match hv : c.cells.getD a.index c.fill with
        | .num z =>
          if h : a.block ≠ 0 ∧ a.index < c.size ∧ c.ty = some .ulong ∧ c.generation = 0 ∧
              Memory.cellPhase c a.index = .live ∧ z = ↑n ∧ m.constantFloor = none then
            return ⟨a,⟨f,hf,hd⟩,c,h.1,hc,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
              hv.trans (congrArg Value.num h.2.2.2.2.2.1),trivial,h.2.2.2.2.2.2⟩
          else none
        | _ => none
      | _ => none

private structure Site (st : State) where
  info : Info
  tail : Code
  counts : Counts
  memory : Memory
  invoked : st = .live (.invoke info emptyName [0] :: tail) [.ptr counts.loc] memory
  live : counts.live memory
  used : ∃ c, Slot memory counts.used c counts.usedGen .ulong .live (.num 0)
  limit : ∃ d, Slot memory counts.limit d counts.limitGen .ulong .live (.num 3)
  unique : cellKey counts.used ≠ cellKey counts.limit
  room : memory.blocks.size + 1 ≤ 2^31

private def inspect (st : State) : Option (Site st) := do
  match hst : st with
  | .live (.invoke i fn [0] :: k) [.ptr a] m =>
    match hb : m.blocks[a.block]? with
    | some (some b) =>
      if h : fn = emptyName ∧ a.block ≠ 0 ∧ a.index < b.size ∧ b.ty = some (.record ringName) ∧
          b.phase = .live ∧ b.elements = none ∧ b.derivedRoot = none ∧ b.arraySite = none ∧
          m.constantFloor = none ∧ m.blocks.size + 1 ≤ 2^31 then
        let x ← field? m b sizeId 0
        let y ← field? m b capacityId 3
        if ne : cellKey x.val ≠ cellKey y.val then
          let s : Counts := ⟨a,x.val,y.val,0,0⟩
          return ⟨i,k,s,m,by rw [hst,h.1],by
            obtain ⟨_,nz,bd,ty,ph,el,der,arr,rt,_⟩ := h
            exact ⟨b,⟨⟨nz,hb,bd,ty,ph,el,der,rt⟩,arr,x.property.1,y.property.1⟩⟩,
            x.property.2,y.property.2,ne,h.2.2.2.2.2.2.2.2.2⟩
        else none
      else none
    | _ => none
  | _ => none

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def current := (inspect start).get (by decide +kernel)
def counts : Counts := current.counts
def memory : Memory := current.memory

theorem reached : ∃ i k, Reaches window .all (initial window)
    (.live (.invoke i emptyName [0] :: k) [.ptr counts.loc] memory) := by
  refine ⟨current.info,current.tail,?_⟩
  exact current.invoked ▸ path window 111 (initial window)

theorem live : counts.live memory := current.live

theorem ready : counts.ready memory 0 3 := by
  obtain ⟨b,l⟩ := live
  obtain ⟨f,hf,fd⟩ := l.used
  obtain ⟨g,hg,gd⟩ := l.limit
  obtain ⟨c,hc⟩ := current.used
  obtain ⟨d,hd⟩ := current.limit
  exact ⟨b,l.receiver,⟨f,counts.used,c,counts.usedGen,hf,fd,hc⟩,
    ⟨g,counts.limit,d,counts.limitGen,hg,gd,hd⟩⟩

theorem empty : Observation window memory counts.loc emptyName (.num 1) := by
  obtain ⟨_,receiver,used,_⟩ := ready
  exact Ring.empty linkWindow receiver used

theorem reject_nonempty : ¬ counts.ready memory 1 3 := by
  rintro ⟨b,r,⟨f,d,c,_,hf,fd,hc⟩,_⟩
  obtain ⟨b',r',⟨f',d',c',_,hf',fd',hc'⟩,_⟩ := ready
  cases Option.some.inj (Option.some.inj (r.present.symm.trans r'.present))
  cases Option.some.inj (hf.symm.trans hf')
  cases Option.some.inj (fd.symm.trans fd')
  cases Option.some.inj (Option.some.inj (hc.present.symm.trans hc'.present))
  exact (by decide : (1 : Int) ≠ 0) (Value.num.inj (hc.stored.symm.trans hc'.stored))

private def cells : Batch :=
  [(cellKey counts.used,.cell counts.usedGen .ulong .live (.num 0)),
   (cellKey counts.limit,.cell counts.limitGen .ulong .live (.num 3))]

private theorem absent (k : Key) (e : Entry) (h : Valid {} k e) : False := by
  obtain ⟨b,hb⟩ := h.present
  change (#[none] : Array (Option Block))[k.1]? = some (some b) at hb
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  change k.1 < 1 at bound
  rw [show k.1 = 0 by omega] at hb
  cases hb

/-- Both distinct live tickets can actually be issued in the reached
    memory. Other entries can remain outside this small observer view. -/
theorem issue {γ : GName} :
    heap γ {} ⊢ |==> (heap γ memory ∗ counts.own γ (0,3)) := by
  obtain ⟨_,used⟩ := current.used
  obtain ⟨_,limit⟩ := current.limit
  have valid : ∀ k e, (k,e) ∈ cells → Valid memory k e := by
    intro k e h
    simp only [cells,List.mem_cons,List.not_mem_nil,_root_.or_false] at h
    rcases h with h|h
    · cases h; exact .element used
    · cases h; exact .element limit
  have unique : (cells.map Prod.fst).Nodup := by
    simp [cells,counts,current.unique]
  have get := Batch.issue (γ := γ) (P := Valid {}) unique valid
    (fun k e h => (absent k e h).elim) (fun k e h => (absent k e h).elim)
  simp only [tickets,cells] at get
  unfold heap
  iintro H
  imod get $$ H with ⟨W,N,C,-⟩
  unfold Counts.own cell
  imodintro
  iframe

end Theseus.Library.Ring.Example
