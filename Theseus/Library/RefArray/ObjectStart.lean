import Theseus.Library.RefArray.ObjectScope
import Theseus.Library.Mini.LocalPlan
import Theseus.Library.Mini.LocalTracked

/-! Build the caller's plan and two named objects in order. The exact
five-slot effects include the constructor receivers and temporaries.
No placement address is assumed before the corresponding declaration. -/
namespace Theseus.Library.RefArray.Caller.Objects
open Logic Logic.Indexed Mini

structure Locations where
  id : String
  plan : String
  ctorX : String
  ctorY : String
  refX : String
  refY : String

def plan (l : Locations) : Fresh := ⟨({} : Memory).blocks,l.id,{},[{}]⟩
def resource (l : Locations) := (plan l).plan

def planScope (q : Plan) : Scope :=
  {names := [(q.id,q.loc)],owned := [q.root],exits := [("",.loc q.loc)]}

def oneScope (g : File) (q : Plan) (x : Item) : Scope :=
  {names := [(g.lhs,x.loc),(q.id,q.loc)],owned := [x.root,q.root]
   exits := [(trackedDtorName,.loc x.loc),("",.loc q.loc)]}

def first (g : File) (q : Plan) (m : Memory) : Fresh :=
  ⟨m.blocks,g.lhs,planScope q,[{}]⟩

def second (g : File) (q : Plan) (x : Item) (m : Memory) : Fresh :=
  ⟨m.blocks,g.rhs,oneScope g q x,[{}]⟩

def declaration (id ctor lit arg : String) (q : Plan) (n : Int) :=
  Stmt.seq [.decl (RecordLocal.binding id trackedCls)
    (.construct ⟨trackedTy,.prvalue,ctor⟩ trackedCtorName
      [.lit ⟨.int,.prvalue,lit⟩ n,.var ⟨planTy,.lvalue,arg⟩ q.id])]

def pre (g : File) (l : Locations) (a b : Int) :=
  [LocalPlan.stmt (plan l) ⟨planTy,.prvalue,l.plan⟩,
   declaration g.lhs l.ctorX g.literalX l.refX (resource l) a,
   declaration g.rhs l.ctorY g.literalY l.refY (resource l) b]

structure Conditions (g : File) (l : Locations) (a b : Int) : Prop where
  name : l.id ≠ g.lhs ∧ l.id ≠ g.rhs
  fits : Fits a ∧ Fits b
  room : 21 + g.tail.cost ≤ 2^31

variable {g : File} {q : Plan} {l : Locations} {x y : Item} {p : Program}
  {a b : Int} {m u v : Memory} {j : Nat} {c : Block}

theorem plan_layout (l : Locations) : (plan l).planScope = planScope (resource l) := by
  simp [Fresh.planScope,Memory.schedule,Fresh.named,planScope,plan,resource,Fresh.plan,Fresh.site,Mini.Site.loc,Plan.loc]

private theorem distinct {i j : Nat} (h : i ≠ j) :
    (Value.loc ⟨i,0⟩ != Value.loc ⟨j,0⟩) = true := by
  change (!(i == j && true)) = true
  simp [h]

theorem first_layout (lt : q.root < m.blocks.size) :
    (first g q m).trackedScope = oneScope g q ((first g q m).item a) := by
  simp [first,Fresh.trackedScope,Fresh.named,Memory.schedule,Fresh.site,Mini.Site.loc,planScope,
    oneScope,Item.loc,Plan.loc,Fresh.item,distinct (Nat.ne_of_lt lt)]

theorem second_layout (lt : q.root < x.root) (le : x.root < m.blocks.size) :
    (second g q x m).trackedScope = scope g q x ((second g q x m).item b) := by
  simp [second,Fresh.trackedScope,Fresh.named,Memory.schedule,Fresh.site,Mini.Site.loc,scope,
    oneScope,Item.loc,Plan.loc,Fresh.item,distinct (Nat.ne_of_lt le),distinct (Nat.ne_of_lt (Nat.lt_trans lt le))]

theorem cover_plan (h : LocalEffect (plan l) m (plan l).planScope)
    (live : m.blocks[j]? = some (some c)) : (resource l).owns j := by
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  rw [h.size] at lt
  have lo : (plan l).bs.size ≤ j := by
    apply Nat.le_of_not_gt
    intro earlier
    have old := (h.other j earlier).symm.trans live
    cases j <;> simp [plan] at old
  have away : j ≠ (plan l).bs.size+4 := by
    rintro rfl
    cases h.retired.symm.trans live
  change (plan l).bs.size ≤ j ∧ j ≤ (plan l).bs.size+3
  omega

theorem cover_local {obj : Fresh} (h : LocalEffect obj m obj.trackedScope)
    (live : m.blocks[j]? = some (some c)) :
    (obj.item a).owns j ∨ obj.bs[j]? = some (some c) := by
  by_cases prev : j < obj.bs.size
  · exact .inr ((h.other j prev).symm.trans live)
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  rw [h.size] at lt
  have away : j ≠ obj.bs.size+4 := by rintro rfl; cases h.retired.symm.trans live
  have tail : j ≠ obj.bs.size+3 := by rintro rfl; cases (h.extra rfl).symm.trans live
  left
  simp only [Item.owns,Fresh.item]
  omega

end Theseus.Library.RefArray.Caller.Objects
