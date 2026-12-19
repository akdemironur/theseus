import Theseus.Library.Mini.Members

open Theseus Theseus.Logic Theseus.Library ScalarFields

-- Every member is destroyed before complete-object retirement, even
-- when their physical indices are interleaved with unrelated objects.
example {m : Memory} {p : Program} {k : Code} {vs : Stack} {root : Nat} {b : Block}
    (nz : root ≠ 0) (live : m.constantFloor = none)
    (hdr : m.blocks[root]? = some (some b))
    (shape : Shape b [⟨"a",root+3,0⟩,⟨"b",root+1,8⟩])
    (a : Field.Live ⟨"a",root+3,0⟩ m root) (d : Field.Live ⟨"b",root+1,8⟩ m root) :
    ∃ out, To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m) (.live k vs out) ∧
      out.blocks[root+2]? = m.blocks[root+2]? ∧ out.blocks[root+3]? = some none := by
  obtain ⟨out,path,change⟩ := teardown (p := p) (k := k) (vs := vs) shape hdr nz
    (by simp [locations]) (by
      intro f mem
      simp at mem
      rcases mem with rfl|rfl
      · exact a
      · exact d) live
  obtain ⟨_,_,_,_,hit⟩ := a
  have bound : root+3 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hit).choose
  exact ⟨out,path,change.same _ (by omega) (by simp [locations]),
    change.freed _ (by simp [locations])⟩

-- Distinct field declarations alone cannot justify duplicate teardown.
example (x y : Field) (same : x.block = y.block) :
    ¬ (locations [x,y]).Nodup := by simp [locations,same]

example {r : Mini.Plan} {m : Memory} {p : Program} {k : Code} {vs : Stack}
    (h : Mini.PlanLayout m r) :
    ∃ out, To p (.live (.destroy "" (.loc r.loc) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 r.owns r.owns := h.destroy
