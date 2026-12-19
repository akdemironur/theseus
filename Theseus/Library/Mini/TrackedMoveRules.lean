import Theseus.Library.Mini.TrackedTransfer
import Theseus.Library.Mini.TrackedMoveConstruct

/-! A move constructor issues exactly one new identity, returns the
source ticket with value zero and leaves unrelated plan tickets framed. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {q : Plan} {x : Item}

def build (m : Memory) (q : Plan) (x : Item) : Build := ⟨m,q,x.value⟩
def after (m : Memory) (q : Plan) (x : Item) :=
  (((build m q x).moved x).allocated 1).enter

theorem complete (h : ItemAt m q x) :
    Constructed m (after m q x) x ∧ ItemAt (after m q x) q (target m x) ∧
      ItemAt (after m q x) q (changed x 0) := by
  let f := build m q x
  let g := f.moved x
  have bound : x.root+2 < m.blocks.size := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
  have extent : g.m.blocks.size = m.blocks.size := by
    simp [g,f,build,Build.moved,replace,put]
  have id : g.x = target m x := Build.moved_x f x
  have nz : g.x.root ≠ 0 := by rw [id]; change m.blocks.size ≠ 0; omega
  have sep : ∀ j, (target m x).owns j → ¬x.owns j := by
    simp only [Item.owns,target]
    omega
  have earlier : ∀ j, j < m.blocks.size → (after m q x).blocks[j]? = g.m.blocks[j]? :=
    fun j lt => g.earlier _ (by omega) 1
  have dead : (after m q x).blocks[m.blocks.size+3]? = some none := by
    change (g.allocated 1).blocks[m.blocks.size+3]? = _
    simp only [Build.allocated,Object.holes,Build.blocks,Array.getElem?_push,Array.size_push,extent]
    rfl
  refine ⟨⟨rfl,?_,dead,fun j lt other => (earlier j lt).trans ((effect h 0).same j lt other),
    sep⟩,?_,?_⟩
  · change (g.allocated 1).blocks.size = _
    simp [Build.allocated,Build.blocks,Object.holes,extent]
  · rw [← id]
    exact (Build.ready nz h.plan.runtime 1).transport (fun _ _ _ => rfl) h.plan.runtime
  · exact (update h 0).transport (fun j _ lt => earlier j (by simpa [replace,put] using lt))
      h.plan.runtime

theorem constructor {p : Program} (link : Header.Linked library p) : Constructor p concrete := by
  intro γ m q x e s t k vs live room read
  have l : ItemLayout m x := live
  have here := l.transport (out := m.enter) (fun _ _ _ => rfl) l.direct.runtime
  rw [show concrete.own = item from rfl]
  refine Rule.inspect (item.read (r := q) here) ?_
  intro h
  have old : ItemAt m q x := h.transport (fun _ _ _ => rfl) l.direct.runtime
  obtain ⟨facts,dst,src⟩ := complete old
  let f := build m q x
  have run := Build.new_move (f := f) (s := s) (t := t) link old rfl room read k vs
  refine Rule.lift (out := after m q x) (exit := .value (.ptr (target m x).loc)) (word := []) run ?_
  have step := issue (γ := γ) (itemBatch.covers h) dst src facts.apart
    (fun _ hit => hit.elim (fun a => .inr a.1) (fun a => .inl a)) facts.prior
  unfold constructed item
  iintro ⟨W,T⟩
  imod step $$ [$W $T] with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,facts,dst.layout,src.layout⟩

end Theseus.Library.Mini.Tracked.Transfer
