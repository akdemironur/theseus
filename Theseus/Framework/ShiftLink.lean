import Theseus.Framework.Shift

/-! A literal aggregate link after a declaration shift. Preserve both
    native positions and all matching definitions. The uniqueness premise
    on the executable excludes competing rows after the prefix. This lemma
    only lifts positive reads. An absence needs a new check. -/
namespace Theseus.Framework.Transport.Shift

private theorem named {α : Type} {h p : List α} {name : α → String}
    {key : String} {x : α} (before : h = p.take h.length)
    (unique : (p.map name).Nodup) (found : h.filter (name · == key) = [x]) :
    p.filter (name · == key) = [x] := by
  obtain ⟨tail,rfl⟩ := List.prefix_iff_eq_take.mpr before
  rw [List.map_append] at unique
  have mem : x ∈ h.filter (name · == key) := found.symm ▸ List.mem_singleton_self _
  obtain ⟨left,ok⟩ := List.mem_filter.mp mem
  have empty : tail.filter (name · == key) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y present
    obtain ⟨right,eq⟩ := List.mem_filter.mp present
    exact (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem left)
      _ (List.mem_map_of_mem right) ((eq_of_beq ok).trans (eq_of_beq eq).symm)
  rw [List.filter_append,found,empty,List.append_nil]

private theorem position {α : Type} {h p : List α} {i : Nat} {x : α}
    (before : h = p.take h.length) (atSlot : h[i]? = some x) : p[i]? = some x := by
  obtain ⟨valid,_⟩ := List.getElem?_eq_some_iff.mp atSlot
  rw [before,List.getElem?_take_of_lt valid] at atSlot
  exact atSlot

theorem Checked.link {s : Shift} {p h q : Program} {d : Method} {r i t j : Nat}
    (move : s.Checked p h d r i t j) (linked : Header.Linked h q) :
    s.Checked p q d r i t j := by
  have target : Binding.Holds q {d.call with functions := [d.fn s.action d.mapped]} :=
    ⟨named linked.funcs linked.uniqueFuncs move.target.rows,
      (linked.constant move.toRealization.toLookup).symm.trans move.target.constant⟩
  exact ⟨⟨move.source,move.unique,target,move.original,
      named linked.records linked.uniqueRecords move.shifted,move.body,move.endCall,move.barrier⟩,
    move.sourceDecl,position linked.funcs move.targetDecl,move.sourceRecord,
    position linked.records move.targetRecord,move.only,move.plain,move.allowed⟩

end Theseus.Framework.Transport.Shift
