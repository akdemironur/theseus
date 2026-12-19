import Theseus.Library.Mini.RelocateFrame

/-! Both declarations are references into live but disjoint dynamic
objects. The second initializer runs with the first name in scope. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def first (m : Memory) (y : Item) := LocalReference.alias m.enter {} m.scopes "d32" y.loc
def aliases (m : Memory) (y x : Item) :=
  LocalReference.alias (first m y) (LocalReference.named {} "d32" y.loc) m.scopes "d33" x.loc

variable {p : Program} {m : Memory} {q u : State} {s t : Site} {j i : Nat} {b : Budget}
  {x y : Item} {k : Code} {vs : Stack}

theorem Frame.destination (f : Frame m s q t u j i b) (dst : u.Borrow i y) :
    Eval p Relocate.destination m.enter (.loc y.loc) m.enter := by
  have v := f.tmp.enter
  have base : Eval p (Source.refLoad "d30" "138:23" Source.data) m.enter (.ptr u.ptr) m.enter :=
    v.vector.read .data f.lookup _
  have idx : Eval p (Source.readVar "138:32" "d31") m.enter (.num i) m.enter :=
    eval_read (Eval.var (by exact f.cursor)) (f.slot.transport rfl f.original.runtime)
      (by intro bad; cases bad)
  have target := (v.items _ dst.mem).layout.direct.designate
  have table := v.table
  unfold State.Borrow at dst
  rcases u with ⟨plan,root,xs,cap⟩
  cases table with
  | zero => simp at dst
  | live a => exact Eval.dereference (a.table.read base idx (slots_live dst _)) target

theorem Frame.donor (f : Frame m s q t u j i b) (src : q.Borrow i x) :
    Eval p Relocate.donor (first m y) (.loc x.loc) (first m y) := by
  have rt : (first m y).constantFloor = none := f.original.runtime
  have ready : Ready (first m y) s q := f.original.extend (fun _ _ => rfl) rt
  have ctx : Context (first m y) s q := by
    obtain ⟨a,look,rest⟩ := f.context.bound
    exact ⟨a,look,rest⟩
  have idx : Eval p (Source.readVar "139:28" "d31") (first m y) (.num i) (first m y) :=
    eval_read (Eval.var (by exact f.cursor)) (f.slot.transport rfl rt) (by intro bad; cases bad)
  exact (ctx.inside ready.vector).element ready src _ _ idx

theorem Frame.bind (f : Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y) :
    To p (.live (.exec body :: k) vs m)
      (.live (.exec assignment :: .exec advance :: .leave :: k) vs (aliases m y x)) := by
  have a : Exec p bindDst m.enter (first m y) :=
    LocalReference.declare (f.destination dst) rfl (f.tmp.enter.items _ dst.mem).layout.direct.element
      (fun _ _ => rfl)
  have old : Ready (first m y) s q := f.original.extend (fun _ _ => rfl) f.original.runtime
  have z : Exec p bindSrc (first m y) (aliases m y x) :=
    LocalReference.declare (f.donor src) rfl (old.items _ src.mem).layout.direct.element (fun _ _ => rfl)
  exact Arguments.block.trans ((a _ _).trans (z _ _))

theorem Frame.transfer (link : Header.Linked library p) (f : Frame m s q t u j i b)
    (src : q.Borrow i x) (dst : u.Borrow i y) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) :
    ∃ out, To p (.live (.exec body :: k) vs m)
      (.live (.exec advance :: .leave :: k) vs out) ∧
      Changes (aliases m y x) out 1 (Tracked.Transfer.writes y x) ∧
      ItemAt out u.plan (Tracked.changed y x.value) ∧ ItemAt out q.plan (Tracked.changed x 0) := by
  let mid := aliases m y x
  have rt : mid.constantFloor = none := f.original.runtime
  have a : ItemAt mid q.plan x := (f.original.items _ src.mem).transport (fun _ _ _ => rfl) rt
  have z : ItemAt mid u.plan y := (f.tmp.items _ dst.mem).transport (fun _ _ _ => rfl) rt
  have left : Eval p lhs mid (.ptr y.loc) mid :=
    Object.addressOf (Eval.var (by rfl)) z.layout.direct.address
  have right : Eval p rhs mid (.loc x.loc) mid :=
    Eval.cast (Eval.var LocalReference.lookup) (by decide) rfl
  let tail := Instr.exec advance :: .leave :: k
  obtain ⟨out,path,step,held,reset⟩ := Tracked.Transfer.assign
    (i := Source.info "140:7" trackedTy .lvalue) (k := .drop :: tail)
    (order := [0,1]) (stack := .loc x.loc :: .ptr y.loc :: vs) (vs := vs)
    link z a (f.distinct src dst) rfl (fun _ _ => ordinary _ _) room
  have call := Segment.call2 path (by intro ne; cases ne) left right
  refine ⟨out,(f.bind src dst).trans ?_,step,held,reset⟩
  refine To.step (u := .live (.eval (.call (Source.info "140:7" trackedTy .lvalue)
    trackedAssignName [lhs,rhs]) :: .drop :: tail) vs mid) rfl rfl ?_
  exact call.trans (Segment.one rfl rfl)

end Theseus.Library.Mini.Relocate
