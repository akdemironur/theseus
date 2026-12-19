import Theseus.Library.OneField

/-! Ending any number of live direct scalar members. Member order is
declaration order, independent of block numbers and byte offsets.
The resulting ended subobjects are still attached to their parent. -/
namespace Theseus.Library.ScalarFields
open Logic OneField

structure Field where
  id : String
  block : Nat
  offset : Nat

def Field.loc (f : Field) : Addr := ⟨f.block,0⟩
def Field.desc (f : Field) : Member := ⟨f.id,false,some f.loc,f.offset⟩
def Field.action (f : Field) : String × Value := ("",.loc f.loc)
def Field.destroy (f : Field) := Instr.destroy "" (.loc f.loc)
def Field.Live (f : Field) (m : Memory) (root : Nat) :=
  f.block ≠ 0 ∧ ∃ t v, Memory.scalarElement t = true ∧
    m.blocks[f.block]? = some (some (member root f.offset t v))
def Field.Ended (f : Field) (bs : Array (Option Block)) (root : Nat) :=
  ∃ t v, bs[f.block]? = some (some (ended (member root f.offset t v)))
def locations (xs : List Field) := xs.map Field.block

structure Shape (b : Block) (xs : List Field) : Prop where
  complete : b.storage ≠ .member
  whole : b.whole = none
  elems : b.elements = none
  pending : b.pending = none
  fields : b.fields = xs.map Field.desc

structure Ended (m out : Memory) (root : Nat) (xs : List Field) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  same : ∀ j, j ∉ locations xs → out.blocks[j]? = m.blocks[j]?
  members : ∀ f ∈ xs, f.Ended out.blocks root

variable {m : Memory} {root j : Nat} {b : Block} {p : Program} {k : Code} {vs : Stack}
  {xs : List Field} {f : Field}

theorem Field.Live.mk {t : Ty} {v : Value} (nz : f.block ≠ 0)
    (present : m.blocks[f.block]? = some (some (member root f.offset t v)))
    (scalar : Memory.scalarElement t = true) : f.Live m root := ⟨nz,t,v,scalar,present⟩

theorem locations.cons : locations (f :: xs) = f.block :: locations xs := rfl

theorem actions (live : ∀ f ∈ xs, f.Live m root) :
    m.fieldActions (xs.map Field.desc) = xs.reverse.map Field.action := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨_,_,_,_,present⟩ := live f (.head _)
    have tail := ih (fun g h => live g (.tail f h))
    unfold Memory.fieldActions at tail ⊢
    rw [List.map_cons,List.reverse_cons,List.filterMap_append,tail,
      List.reverse_cons,List.map_append]
    simp [Field.desc,Field.loc,Field.action,List.filterMap_cons,guard,present,member]
    rfl

theorem run (live : ∀ f ∈ xs, f.Live m root) (unique : (locations xs).Nodup) :
    ∃ out, To p (.live (xs.map Field.destroy ++ k) vs m) (.live k vs out) ∧
      Ended m out root xs := by
  induction xs generalizing m with
  | nil => exact ⟨m,Segment.refl,rfl,rfl,fun _ _ => rfl,by simp⟩
  | cons f xs ih =>
    obtain ⟨nz,t,v,scalar,present⟩ := live f (.head _)
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have ne (g : Field) (hg : g ∈ xs) : f.block ≠ g.block :=
      fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
    let mid := replace m f.block (ended (member root f.offset t v))
    have active : ∀ g ∈ xs, g.Live mid root := by
      intro g hg
      obtain ⟨n,u,w,scalar,slot⟩ := live g (.tail f hg)
      exact ⟨n,u,w,scalar,by simp [mid,replace,ne g hg,slot]⟩
    obtain ⟨out,path,done⟩ := ih active rest
    refine ⟨out,(destroy_member (a := f.loc) nz present scalar).trans path,done.scopes,
      done.size.trans (by simp [mid,replace]),?_,?_⟩
    · intro j outside
      obtain ⟨notFirst,other⟩ := not_or.mp (mt List.mem_cons.mpr outside)
      rw [done.same j other]
      simp [mid,replace,Ne.symm notFirst]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|inside
      · refine ⟨t,v,?_⟩
        rw [done.same _ fresh]
        simp [mid,replace,(Array.getElem?_eq_some_iff.mp present).choose]
      · exact done.members _ inside

theorem endMembers (shape : Shape b xs) (header : m.blocks[root]? = some (some b))
    (live : ∀ f ∈ xs, f.Live m root) (unique : (locations xs).Nodup) :
    ∃ out, To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m)
        (.live (.endObject (.loc ⟨root,0⟩) :: k) vs out) ∧ Ended m out root xs := by
  have rev : locations xs.reverse = (locations xs).reverse := by simp [locations]
  obtain ⟨out,path,done⟩ := run (p := p) (vs := vs) (k := .endObject (.loc ⟨root,0⟩) :: k)
    (xs := xs.reverse) (fun f h => live f (List.mem_reverse.mp h)) (by rw [rev]; exact List.pairwise_reverse.mpr (unique.imp Ne.symm))
  refine ⟨out,To.step ?_ rfl path,done.scopes,done.size,?_,?_⟩
  · change [State.live (memberCode (.loc ⟨root,0⟩) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,header,shape.elems,shape.fields,actions live,
      List.map_map,List.append_assoc,List.singleton_append]
    rfl
  · exact fun j h => done.same j (by simpa only [rev,List.mem_reverse] using h)
  · exact fun f h => done.members f (List.mem_reverse.mpr h)

end Theseus.Library.ScalarFields
