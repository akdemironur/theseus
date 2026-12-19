import Theseus.Library.Mini.CopySchedule
import Theseus.Library.ScalarExit

/-! The unnamed scalar action for the loop index precedes the
scheduled temporary destructor in the containing scope. Both holes
are skipped at the eventual scope exit. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {j i root : Nat} {k : Code} {vs : Stack}
  {sc : Scope} {rest : List Scope} {t : Site} {u : State}

theorem dropIndex (slot : Slot m ⟨j,0⟩ (index i) 0 .int .live (.num i)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) :=
  ScalarExit.destroy ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ slot.nz slot.present

theorem expire (scopes : m.scopes = sc :: rest) (owned : sc.owned = [j,root])
    (dead : m.blocks[j]? = some none) (gone : m.blocks[root]? = some none) :
    To p (.live (.expire :: k) vs m) (.live k vs ⟨m.blocks,rest⟩) := by
  have empty (bs : Array (Option Block)) (n r : Nat) (hole : bs[r]? = some none) :
      Memory.retire n bs r = bs := by cases n <;> simp [Memory.retire,hole]
  have leave : m.leave = ⟨m.blocks,rest⟩ := by
    simp [Memory.leave,scopes,owned,dead,gone,Memory.expire,empty _ _ _ dead,empty _ _ _ gone]
  rw [← leave]
  exact Segment.one rfl rfl

def ScopeOf (m : Memory) (t : Site) (j : Nat) :=
  ∃ sc rest, m.scopes = sc :: rest ∧ sc.owned = [j,t.root] ∧ sc.exits = [(dtorName,.loc t.loc)]

theorem ScopeOf.keep {out : Memory} (h : ScopeOf m t j) (scopes : out.scopes = m.scopes) :
    ScopeOf out t j := by
  obtain ⟨sc,rest,eq,more⟩ := h
  exact ⟨sc,rest,scopes.trans eq,more⟩

theorem actions_live {block : Block} (scope : ScopeOf m t j)
    (count : m.blocks[j]? = some (some block)) (live : block.phase = .live)
    (tmp : Ready m t u) (ne : j ≠ t.root) :
    m.actions = [("",.loc ⟨j,0⟩),(dtorName,.loc t.loc)] := by
  obtain ⟨sc,rest,eq,owned,exits⟩ := scope
  have obj : m.blocks[t.root]? = some (some (t.header .live)) := tmp.layout.vector.direct.present
  have first : (Value.loc t.loc == Value.loc ⟨j,0⟩) = false := by
    change (t.root == j && (0 : Nat) == 0) = false
    simp [Ne.symm ne]
  have active : (some (some block)).join.any (fun b => b.phase != .ended || b.owedAt.isSome) = true := by
    change (block.phase != .ended || block.owedAt.isSome) = true
    rw [live]
    rfl
  simp only [Memory.actions,eq,owned,exits,List.filter_cons,show t.loc.block = t.root from rfl,count,obj,active]
  change Memory.interleaveExits [j,t.root] [(dtorName,.loc t.loc)] = _
  have last : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change (t.root == t.root && (0 : Nat) == 0) = true
    simp
  simp [Memory.interleaveExits,first,last]

theorem actions (scope : ScopeOf m t j)
    (slot : Slot m ⟨j,0⟩ (index i) 0 .int .live (.num i))
    (tmp : Ready m t u) (ne : j ≠ t.root) :
    m.actions = [("",.loc ⟨j,0⟩),(dtorName,.loc t.loc)] :=
  actions_live scope slot.present rfl tmp ne

end Theseus.Library.Mini.Copy
