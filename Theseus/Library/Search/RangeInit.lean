import Theseus.Library.Search.RangeStorage
import Theseus.Library.Reverse.ClientArray

/-! The three scalar clauses of Range<T>. Initialization writes first,
last and key in declaration order, before any search. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed

theorem literal_uint {z : Int} (fit : Scalar.unsigned.fits z) (site : String) :
    literal ⟨.uint,.prvalue,site⟩ z = .num z := by
  change Value.num (z % 4294967296) = _
  simp only [Scalar.fits] at fit
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem literal_num {d : Template} {z : Int} (fit : d.kind.fits z) (site : String) :
    literal ⟨d.elem,.prvalue,site⟩ z = .num z := by
  unfold Template.elem
  cases h : d.kind <;> rw [h] at fit
  · exact Automatic.Site.literal_int site fit
  · exact literal_uint fit site

structure Locations where
  start : String
  field : Field → String

def Field.expr (u : Field) (d : Template) (r : Request) (l : Locations) :=
  Expr.lit ⟨u.ty d,.prvalue,l.field u⟩ (u.value r)

def rangeDecl (d : Template) (id : String) (r : Request) (l : Locations) :=
  Stmt.seq [.decl ⟨id,d.rangeTy,false⟩ (.aggregate ⟨d.rangeTy,.prvalue,l.start⟩
    .braces [Field.first.expr d r l,Field.last.expr d r l,Field.key.expr d r l])]

namespace RangeSite
variable {f : RangeSite} {d : Template} {r : Request} {p : Program}
  {u : Field} {k : Code} {vs : Stack} {l : Locations}

theorem found (layout : RangeLayout d) (f : RangeSite) (u : Field) (ph : Phase) :
    (f.header d ph).fields.find? (·.id == u.name d) = some (f.binding d u) := by
  have ids := layout.ids
  simp at ids
  cases u <;> simp [header,binding,Field.name,ids.1.1,ids.1.2,ids.2]

theorem write (layout : RangeLayout d) (nz : f.bs.size ≠ 0)
    (rt : (f.site d).before.constantFloor = none) :
    (f.stage d r (u.number-1)).initField (.loc f.loc) ⟨u.name d,u.ty d,false⟩ (.num (u.value r)) =
      .ok (f.stage d r u.number) := by
  let m := f.stage d r (u.number-1)
  have runtime : m.constantFloor = none := rt
  have obj : Method.Direct m f.loc (f.header d .constructing) d.rangeName :=
    ⟨nz,f.headerAt _ _ _ _,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,runtime⟩
  have member : m.member (.loc f.loc) (u.name d) = .ok (.loc (f.addr u)) :=
    obj.member (found layout f u _) rfl
  have pending : m.blocks[(f.addr u).block]? = some (some (f.reserved d u)) := by
    unfold m stage
    rw [fieldAt]
    cases u <;> rfl
  have pos : (f.addr u).block ≠ 0 := by cases u <;> simp [addr,Field.number]
  have el : m.element (f.addr u) = .ok (f.reserved d u) := by
    simp only [Memory.element,Memory.storageAt,pos,pending,↓reduceIte]
    rfl
  have put : m.initScalar (f.addr u) (.num (u.value r)) = .ok (f.stage d r u.number) := by
    simp only [Memory.initScalar,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ite_eq_left (show (f.addr u).index = 0 ∧ (f.reserved d u).size = 1 ∧
      (f.reserved d u).phase = .reserved ∧ (f.reserved d u).scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
    cases u <;> simp (disch := omega) [m,stage,blocks,addr,Field.number,
      Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  change m.initField _ _ _ = _
  rcases u.numeric d with h|h <;> rw [h] <;>
    simp only [Memory.initField,member,put,Bind.bind,Except.bind] <;> rfl

theorem field (layout : RangeLayout d) (nz : f.bs.size ≠ 0)
    (rt : (f.site d).before.constantFloor = none) (u : Field)
    (first : r.first < 2^32) (last : r.last < 2^32) (fit : d.kind.fits r.key) :
    To p (.live (.evalField (some (.loc f.loc)) ⟨u.name d,u.ty d,false⟩
        (u.expr d r l) :: k) vs (f.stage d r (u.number-1)))
      (.live k vs (f.stage d r u.number)) := by
  have lit : literal ⟨u.ty d,.prvalue,l.field u⟩ (u.value r) = .num (u.value r) := by
    cases u
    · exact literal_uint (z := r.first) (by simp [Scalar.fits]; omega) _
    · exact literal_uint (z := r.last) (by simp [Scalar.fits]; omega) _
    · exact literal_num fit _
  refine LocalAggregate.Site.field (s := f.site d) ?_ (u.scalar d) ?_ (write layout nz rt)
  · rw [← lit]
    exact .lit
  · rcases u.numeric d with h|h <;> rw [h] <;> intros <;> rfl

theorem publish :
    (f.stage d r 3).onExit "" (.loc f.loc) = f.after d r := by
  have root : (f.stage d r 3).blocks[f.loc.block]? =
      some (some (f.header d .constructing)) := f.headerAt _ _ _ _
  simp only [Memory.onExit,Memory.markLive,root,
    show (f.stage d r 3).scopes = (f.site d).named :: f.rest from rfl]
  change Memory.mk ((f.stage d r 3).blocks.setIfInBounds f.bs.size
    (some (f.header d .live))) ((f.site d).scheduled :: f.rest) = _
  simp (disch := omega) [after,stage,blocks,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem declare (record : p.records.find? (·.name == d.rangeName) = some (Source.rangeRecord d))
    (layout : RangeLayout d) (nz : f.bs.size ≠ 0) (space : f.bs.size+4 ≤ 2^31)
    (rt : (f.site d).before.constantFloor = none) (first : r.first < 2^32)
    (last : r.last < 2^32) (fit : d.kind.fits r.key) :
    Exec p (rangeDecl d f.id r l) (f.site d).before (f.after d r) := by
  intro k vs
  let i := Info.mk d.rangeTy .prvalue l.start
  have room : (f.site d).bs.size < 2^31 := by change f.bs.size < _; omega
  refine (LocalAggregate.Site.start (args := [Field.first.expr d r l,Field.last.expr d r l,
    Field.key.expr d r l]) (k := k) (vs := vs) (i := i) room rfl record
    (prepare (r := r) layout nz space) ?_ rfl).trans ?_
  · rcases d.numeric with h|h <;> rw [h] <;> rfl
  refine (field layout nz rt .first first last fit).trans
    ((field layout nz rt .last first last fit).trans
      ((field layout nz rt .key first last fit).trans
        (LocalAggregate.Site.finish publish ?_)))
  have root : (f.after d r).blocks[(f.site d).loc.block]? =
      some (some (f.header d .live)) := f.headerAt _ _ _ _
  simp only [Memory.phaseAt,root,show (f.site d).loc.block ≠ 0 from nz,↓reduceIte]
  rfl

end RangeSite
end Theseus.Library.Search
