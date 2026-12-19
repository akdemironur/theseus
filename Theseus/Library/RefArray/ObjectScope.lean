import Theseus.Library.RefArray.Client
import Theseus.Library.RefArray.Elements
import Theseus.Library.Mini.LocalObjects

/-! Two tracked pointees share an earlier plan. Their fields are
disjoint even when multiple pointer slots designate either object. -/
namespace Theseus.Library.RefArray.Caller.Objects
open Logic Logic.Indexed Mini

def scope (g : File) (q : Plan) (x y : Item) : Scope :=
  {names := [(g.rhs,y.loc),(g.lhs,x.loc),(q.id,q.loc)]
   owned := [y.root,x.root,q.root]
   exits := [(trackedDtorName,.loc y.loc),(trackedDtorName,.loc x.loc),("",.loc q.loc)]}

structure Context (g : File) (q : Plan) (f : Local) (x y : Item) : Prop where
  order : q.root+3 < x.root ∧ x.root+2 < y.root ∧ y.root+2 < f.extent
  ids : f.data.id = g.array ∧ f.name = g.obj
  scope : f.data.scope = scope g q x y
  rest : f.data.rest = [{}]
  plan : PlanAt f.data.before q Budget.initial
  left : LocalItem f.data.before q x g.lhs
  right : LocalItem f.data.before q y g.rhs
  cover : ∀ j : Nat, ∀ b, f.data.blocks[j]? = some (some b) → q.owns j ∨ x.owns j ∨ y.owns j
  room : f.extent + 3 + g.tail.cost + 2 ≤ 2^31

variable {g : File} {q : Plan} {f : Local} {x y : Item} {d : Template}
  {mid : List Bool} {choice : Bool}

theorem active {m : Memory} {id : String} (h : LocalItem m q x id) : Active q m x := by
  refine ⟨h.members,?_⟩
  intro b present
  cases Option.some.inj (Option.some.inj (present.symm.trans h.direct.present))
  rfl

theorem Context.earlier (h : Context g q f x y) : f.Earlier := by
  obtain ⟨a,b,c⟩ := h.order
  constructor
  · intro i mem
    simp [h.scope,Objects.scope] at mem
    omega
  · intro e mem
    simp [h.scope,Objects.scope] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨y.root,by omega,rfl⟩
    · exact ⟨x.root,by omega,rfl⟩
    · exact ⟨q.root,by omega,rfl⟩

theorem Context.pair (h : Context g q f x y) (req : Request d g mid choice) :
    Pair f (objectsOf q) g x y := by
  obtain ⟨a,b,c⟩ := h.order
  refine ⟨⟨active h.left,?_,?_⟩,⟨active h.right,?_,?_⟩,by omega,h.left.direct.runtime,
    h.ids,h.earlier,by have := h.room; omega⟩
  · change ¬ x.owns f.extent
    unfold Item.owns; omega
  · intro block
    simp [Automatic.Site.install,h.scope,Objects.scope,Memory.lookup,List.lookup,h.ids.1,
      beq_eq_false_iff_ne.mpr req.names.2.1,beq_eq_false_iff_ne.mpr req.names.1,objectsOf]
    rfl
  · change ¬ y.owns f.extent
    unfold Item.owns; omega
  · intro block
    simp [Automatic.Site.install,h.scope,Objects.scope,Memory.lookup,List.lookup,h.ids.1,
      beq_eq_false_iff_ne.mpr req.names.2.2.1,objectsOf]
    rfl

def teardown (q : Plan) (x y : Item) : Code :=
  [.destroy trackedDtorName (.loc y.loc),.destroy trackedDtorName (.loc x.loc),
    .destroy "" (.loc q.loc),.expire] ++ ending

theorem Context.cleanup (h : Context g q f x y) :
    f.tail ending = .destroy "" (.loc f.data.addr) :: teardown q x y := by
  have one := h.plan.layout.direct.present
  have two := h.left.direct.present
  have three := h.right.direct.present
  have order := h.order
  have same : ∀ a : Addr, (Value.loc a == Value.loc a) = true := by
    intro a; change (a.block == a.block && a.index == a.index) = true; simp
  have diff : (Value.loc y.loc == Value.loc ⟨f.extent,0⟩) = false := by
    change (y.root == f.extent && true) = false
    simp [show y.root ≠ f.extent by omega]
  simp only [Item.loc,Plan.loc] at one two three diff
  simp [Local.tail,Local.earlier,Local.pending,Local.usable,Local.active,h.scope,Objects.scope,
    Item.loc,Plan.loc,one,two,three,Item.localHeader,Item.header,Plan.header,Memory.interleaveExits,
    show (Phase.live != Phase.ended) = true by rfl,same,diff,teardown]
  rfl

end Theseus.Library.RefArray.Caller.Objects
