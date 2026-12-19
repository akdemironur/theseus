import Theseus.Library.Mini.ClientEffect
import Theseus.Library.Mini.LocalFootprint

/-! The four declarations derive their sites from the current frontier.
All constructor temporaries have expired when the first push starts. -/
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed

namespace Placement
def initialSite (g : File) : Fresh := ⟨({} : Memory).blocks,g.plan,{},[{}]⟩
def plan (g : File) := (initialSite g).plan
def vector (g : File) (m : Memory) : Fresh := ⟨m.blocks,g.vector,(initialSite g).planScope,[{}]⟩
def first (g : File) (m u : Memory) : Fresh := ⟨u.blocks,g.lhs,(vector g m).scheduled,[{}]⟩
def second (g : File) (m u v : Memory) : Fresh := ⟨v.blocks,g.rhs,(first g m u).trackedScope,[{}]⟩
def owners (g : File) (a : Input) (m u v : Memory) : Owners :=
  ⟨(vector g m).site,(first g m u).item a.x,(second g m u v).item a.y⟩

variable {g : File} {a : Input} {m u v out : Memory} {c : Views} {p : Program}

theorem step1 (h : LocalEffect (initialSite g) m (initialSite g).planScope) :
    (vector g m).before = m := by exact congrArg (Memory.mk m.blocks) h.scopes.symm

theorem step2 (h : Created (vector g m) u) : (first g m u).before = u := by
  exact congrArg (Memory.mk u.blocks) h.scopes.symm

theorem step3 (h : LocalEffect (first g m u) v (first g m u).trackedScope) :
    (second g m u v).before = v := by
  exact congrArg (Memory.mk v.blocks) h.scopes.symm

private theorem diff {i j : Nat} (ne : i ≠ j) :
    (Value.loc ⟨i,0⟩ != Value.loc ⟨j,0⟩) = true := by
  change (!(i == j && true)) = true
  simp [ne]

theorem scope (h1 : (initialSite g).bs.size < m.blocks.size)
    (h2 : m.blocks.size < u.blocks.size) (h3 : u.blocks.size < v.blocks.size) :
    (second g m u v).trackedScope = (owners g a m u v).scope g (plan g) := by
  have h12 := Nat.lt_trans h1 h2
  have h13 := Nat.lt_trans h12 h3
  have h23 := Nat.lt_trans h2 h3
  simp only [owners,second,first,vector,Fresh.trackedScope,Fresh.scheduled,Fresh.planScope,
    Fresh.named,Fresh.site,Memory.schedule,plan,Owners.scope,Item.loc,Fresh.item,Plan.loc,Fresh.plan,
    Site.loc]
  simp [initialSite] at h1 h12 h13
  simp [diff (Nat.ne_of_lt h1),diff (Nat.ne_of_lt h2),diff (Nat.ne_of_lt h3),
    diff (Nat.ne_of_lt h12),diff (Nat.ne_of_lt h13),diff (Nat.ne_of_lt h23),initialSite]

theorem frame
    (h1 : LocalEffect (initialSite g) m (initialSite g).planScope)
    (h2 : Created (vector g m) u)
    (h3 : LocalEffect (first g m u) v (first g m u).trackedScope)
    (h4 : LocalEffect (second g m u v) out (second g m u v).trackedScope)
    (live : c.v.live (vector g m).site (State.empty (plan g)) u)
    (valid : c.pv.live (plan g) out)
    (left : c.lv.live v (plan g) ((first g m u).item a.x) g.lhs)
    (right : c.lv.live out (plan g) ((second g m u v).item a.y) g.rhs) :
    Frame c g (owners g a m u v) none (State.empty (plan g)) out ∧
      out.blocks.size ≤ 22 := by
  have n := h1.size
  have start : (initialSite g).bs.size = 1 := rfl
  have x : u.blocks.size = m.blocks.size + 6 := h2.size
  have y : v.blocks.size = u.blocks.size + 5 := h3.size
  have z : out.blocks.size = v.blocks.size + 5 := h4.size
  have atFirst : c.v.live (vector g m).site (State.empty (plan g)) v :=
    c.v.extend live (fun j lt _ => h3.other j lt) h3.runtime
  refine ⟨⟨⟨rfl,rfl⟩,?_,?_,c.v.extend atFirst (fun j lt _ => h4.other j lt) h4.runtime,valid,
    c.lv.extend left (fun j lt _ => h4.other j lt) h4.runtime,right,?_,?_,?_,?_⟩,by omega⟩
  · change (initialSite g).bs.size + 3 < m.blocks.size ∧ m.blocks.size+4 < u.blocks.size ∧
      u.blocks.size+2 < v.blocks.size ∧ v.blocks.size+2 < out.blocks.size
    omega
  · simp [State.empty,State.dynamic,inside]
  · simp
  · rw [h4.scopes,scope (a := a) (by omega) (by omega) (by omega)]; rfl
  · rw [h4.other 0 (by change 0 < v.blocks.size; omega)]
    change v.blocks[0]? = some none
    rw [h3.other 0 (by change 0 < u.blocks.size; omega)]
    change u.blocks[0]? = some none
    rw [h2.other 0 (by change 0 < m.blocks.size; omega)]
    change m.blocks[0]? = some none
    exact (h1.other _ (by omega)).trans rfl
  · intro j b here
    rcases h4.cover_local (n := a.y) here with hit|prior
    · exact .inr (.inr (.inl hit))
    rcases h3.cover_local (n := a.x) prior with hit|prior
    · exact .inr (.inl hit)
    rcases h2.cover prior with hit|prior
    · exact .inl (.inl (.inl hit))
    rcases h1.cover_plan prior with hit|bad
    · exact .inl (.inr hit)
    cases j <;> simp [initialSite] at bad

end Placement
end Theseus.Library.Mini.Caller
