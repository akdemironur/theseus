import Theseus.LifetimeSite

/-! The two distinct steps at successful member completion. Registration
places a temporary obligation in the caller's scope. Transfer moves it into
the initialized slot, restoring exactly the caller's receiver scope. -/

namespace Theseus.Lifetime

def adoptedDebt (i : Nat) (n : String) (c : Block) : Debt :=
  ⟨⟨i,0⟩, dtor n, {c with phase := .live, scalarPrefix := none, destructor := some (dtor n)}⟩

theorem transfer {p : Program} {g a : Addr} {m : Memory} {b c : Block}
    {n child : String} {j i off : Nat} {outer : List Scope} {k : Code} {q : Queue}
    (w : World p g m q) (lt : g.block < a.block) (later : a.block < i) (before : i < j)
    (sc : m.scopes = {thisScope j with owned := [i,j]} :: outer)
    (ptr : m.blocks[j]? = some (some (thisBlock n a))) (root : m.blocks[a.block]? = some (some b))
    (ix : a.index = 0) (sz : b.size = 1) (building : b.phase = .constructing) (plain : b.elements = none)
    (chain : Chain m a.block) (found : b.fields.find? (·.id == child) = some (slot child i off))
    (ordinaryName : ordinary child = true) (here : m.blocks[i]? = some (some c))
    (phase : c.phase = .constructing) (size : c.size = 1) (kind : c.storage = .member)
    (ty : c.ty = some (.record child)) (position : c.position = some (a.block,off))
    (gen : c.generation = 0) (fresh : c.destructor = none) (base : c.derivedRoot = none)
    (next : ∀ out, World p g out (adoptedDebt i child c :: q) → out.scopes = thisScope j :: outer →
      out.blocks.size = m.blocks.size → (∀ x, x ≠ i → out.blocks[x]? = m.blocks[x]?) →
      Safe p false (adoptedDebt i child c :: q) (.live k [] out)) :
    Safe p false q (.live (.register (dtor child) (.loc ⟨i,0⟩) ::
      .initField (info child) none (field child) :: k) [] m) := by
  let live := {c with phase := .live, scalarPrefix := none}
  let active := {thisScope j with owned := [i,j], exits := [(dtor child, .loc ⟨i,0⟩)]}
  let mid : Memory := {blocks := m.blocks.setIfInBounds i (some live), scopes := active :: outer}
  let x := adoptedDebt i child c
  let out : Memory := {blocks := mid.blocks.setIfInBounds i (some x.block),
                       scopes := thisScope j :: outer}
  have registered : m.onExit (dtor child) (.loc ⟨i,0⟩) = mid := by
    simp +decide [Memory.onExit, Memory.schedule, Memory.markLive, sc, here, phase,
      thisScope, mid, live, active]
  have bound := (Array.getElem?_eq_some_iff.mp here).choose
  have current : mid.blocks[i]? = some (some live) := by simp [mid, bound]
  have installed : out.blocks[i]? = some (some x.block) := by simp [out, mid, bound]
  have prior (t : Nat) (ne : t ≠ i) : mid.blocks[t]? = m.blocks[t]? := by
    simp [mid, Ne.symm ne]
  have keep (t : Nat) (ne : t ≠ i) : out.blocks[t]? = m.blocks[t]? := by
    simp [out, Ne.symm ne, prior t ne]
  have nz : a.block ≠ 0 := by omega
  have owner := (prior a.block (by omega)).trans root
  have receiver := (prior j (by omega)).trans ptr
  have parent : fieldOwner mid none = .ok (.loc a) :=
    fieldOwner_this (show mid.scopes = active :: outer from rfl) rfl (by omega) receiver nz
      owner (by omega) plain
  have member : mid.initField (.loc a) (field child) (.loc ⟨i,0⟩) = .ok out :=
    adopt_slot owner nz ix sz (chain.frame (fun t le => prior t (by omega))) found ordinaryName
      later current size rfl fresh kind ty position base (s := thisScope j)
      (ss := outer) (d := dtor child) rfl rfl
  have dispatch : initializeField (info child) none (field child) k [.loc ⟨i,0⟩] mid =
      .live k [] out := by
    simp only [initializeField, pop, Bind.bind, Except.bind, parent, member]
    rfl
  have absent : i ∉ ids q := w.pending.avoid here (.inl (by simp [phase]))
  have away (t : Debt) (mem : t ∈ q) : t.addr.block ≠ i :=
    fun eq => absent (eq ▸ mem_id mem)
  have waiting : Pending mid q :=
    w.pending.preserve fun t mem => (prior _ (away t mem)).trans (w.pending.get t mem)
  have valid : x.Valid := by
    have named : (dtor child).isEmpty = false := by
      simp [dtor, String.isEmpty_eq_false_iff, String.append_eq_empty_iff]
    exact ⟨show i ≠ 0 by omega, rfl, named, rfl, gen, size,
      .inl ⟨kind, rfl, _, _, position, later⟩⟩
  have pending : Pending out (x :: q) := by
    refine ⟨List.nodup_cons.mpr ⟨absent, w.pending.distinct⟩, ?_, ?_⟩
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact valid
      · exact w.pending.valid _ mem
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact installed
      · exact (keep _ (away _ mem)).trans (w.pending.get _ mem)
  have shared : Shared g out := by
    obtain ⟨nz, ix, v, present, facts⟩ := w.shared
    exact ⟨nz, ix, v, (keep _ (by omega)).trans present, facts⟩
  have lookup : out.lookup "g" = m.lookup "g" := by simp only [Memory.lookup, sc]; rfl
  have ordinary : out.inConstant = m.inConstant := by
    simp only [Memory.inConstant, Memory.constantFloor, sc]; rfl
  have world : World p g out (x :: q) := by
    refine ⟨shared, lookup.trans w.lookup, ordinary.trans w.runtime, w.helperFn, pending, ?_, ?_⟩
    · change g.block ∉ i :: ids q
      simp [w.apart, show g.block ≠ i by omega]
    · exact (w.heap.set (out := mid) here rfl (by constructor <;> rfl)).set
        current rfl (by constructor <;> rfl)
  refine .silent w.protect .register rfl ?_ ?_
  · rw [registered]
    exact ⟨_, _, _, _, _, _, _, active, outer, rfl, here, phase, kind, fresh,
      rfl, rfl, current, rfl, .head _⟩
  rw [registered]
  refine .adopt (x := x) waiting (w.heap.set here rfl (by constructor <;> rfl)) kind ?_ ?_ rfl ?_
    (next out world rfl (by simp [out, mid]) keep)
  · exact ⟨a,b,live,active,outer,_,_,_,thisScope j,owner,building,current,rfl,fresh,rfl,
      ⟨_, List.mem_of_find?_eq_some found, rfl,rfl,position⟩,rfl,rfl,rfl,rfl,rfl,installed⟩
  · rw [← dispatch]
    exact .initField
  · simp only [RollbackTrace.observe, field, installed]
    rfl

end Theseus.Lifetime
