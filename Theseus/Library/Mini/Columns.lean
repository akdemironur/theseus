import Theseus.Library.Mini.MoveSyntax
import Theseus.Library.Mini.GrowthAllocate

/-! A field projection and write rule shared by transfer and reset.
Intermediate records are well-typed even when sizes and table ownership
have not yet reached a public operation boundary. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

namespace Column

def update (u : Column) (q r : State) : State :=
  match u with
  | .plan => {q with plan := r.plan}
  | .data => {q with table := r.table}
  | .count => {q with items := r.items}
  | .capacity => {q with cap := r.cap}

def write (u : Column) (m : Memory) (s : Site) (q r : State) :=
  put m (u.addr s) (u.image s q) (u.value r)

theorem owns (u : Column) (s : Site) : s.owns (u.addr s).block := by
  cases u <;> simp [Site.owns,addr,number]

theorem readable (u : Column) (q : State) : u.value q ≠ .uninit := by
  cases u <;> intro bad <;> cases bad

end Column

variable {m : Memory} {s : Site} {q : State} {phase : Phase} {p : Program} {id : String}

theorem VectorAt.slot (v : VectorAt m s q phase) (u : Column) :
    Slot m (u.addr s) (u.image s q) 0 u.field.ty .live (u.value q) := by
  cases u
  · exact v.plan
  · exact v.data
  · exact v.count
  · exact v.capacity

theorem VectorAt.select (v : VectorAt m s q phase) (u : Column)
    (look : m.lookup id = .ok (.loc s.loc)) (pos : String) :
    Eval p (Source.refField id pos u.field) m (.loc (u.addr s)) m := by
  apply Eval.member (Eval.var look)
  cases u
  · exact v.layout.direct.member (f := ⟨"d12",false,some s.plan,0⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"d13",false,some s.data,8⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"d14",false,some s.count,16⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"d15",false,some s.capacity,20⟩) rfl rfl

theorem VectorAt.read (v : VectorAt m s q phase) (u : Column)
    (look : m.lookup id = .ok (.loc s.loc)) (pos : String) :
    Eval p (Source.refLoad id pos u.field) m (u.value q) m :=
  eval_read (v.select u look pos) (v.slot u) (u.readable _)

theorem Inside.select (h : Inside m s q phase) (u : Column) (pos : String) :
    Eval p (Source.field pos u.field) m (.loc (u.addr s)) m := by
  cases u
  · exact h.plan _
  · exact h.data _
  · exact h.count _
  · exact h.capacity _

theorem VectorAt.change (v : VectorAt m s q phase) (u : Column) (r : State) :
    Changes m (u.write m s q r) 0 s.owns :=
  Changes.write (v.slot u) _ (u.owns s)

theorem VectorAt.replace (v : VectorAt m s q phase) (u : Column) (r : State) :
    VectorAt (u.write m s q r) s (u.update q r) phase := by
  have rt := v.plan.runtime
  have changed := (v.slot u).after (u.typed r)
  have other (c : Column) (ne : (u.addr s).block ≠ (c.addr s).block) :=
    (v.slot c).transport (out := u.write m s q r)
      (by simp [Column.write,put,ne]) rt
  have ne : (u.addr s).block ≠ s.loc.block := by
    cases u <;> simp [Column.addr,Column.number,Site.loc]
  have root := v.layout.direct.transport (out := u.write m s q r)
    (by simp [Column.write,put,ne]) rt
  have field (c : Column) :
      Slot (u.write m s q r) (c.addr s) (c.image s (u.update q r)) 0 c.field.ty .live
        (c.value (u.update q r)) := by
    cases u <;> cases c <;> first
      | exact changed
      | exact other _ (by simp [Column.addr,Column.number])
  exact ⟨⟨root,⟨_,(field .plan).present⟩,⟨_,(field .data).present⟩,
      ⟨_,(field .count).present⟩,⟨_,(field .capacity).present⟩⟩,
    field .plan,field .data,field .count,field .capacity⟩

end Theseus.Library.Mini
