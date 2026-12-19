import Theseus.Library.RefArray.Layout
import Theseus.Framework.Relabel

/-! The three open method contracts preserve the identities of slots and
    referents, including aliased referents. The algorithm that swaps two
    slots is independent. The transition argument follows RefArray.Methods
    with all labels and selected declaration identities parameterized. -/
namespace Theseus.Applications.Slots
open Library Library.RefArray Framework.Part
open Logic Logic.Indexed

structure Names where
  index : String
  offset : String
  site : String → String

structure Checked (p : Program) (d : Template) (n : Names) : Prop where
  index : n.index ≠ "this"
  offset : n.offset ≠ "this"
  capacity : 2 ≤ d.capacity ∧ d.capacity < 2^31
  record : p.records.find? (·.name == d.cls) = some d.record
  size : p.funcs.find? (·.name == d.sizeFn) = some (Framework.Sites.function n.site (Source.size d))
  atRef : p.funcs.find? (·.name == d.atFn) =
    some (Framework.Sites.function n.site (Source.atRef d n.index))
  slot : p.funcs.find? (·.name == d.slotFn) =
    some (Framework.Sites.function n.site (Source.slot d n.offset))

def returned (fn : Func) : Query Expr := do
  expression (← statement fn.body 0)

def Returns (p : Program) (m : Memory) (s : Site) (name : String) (args : Stack)
    (cost : Nat) (result : Value) : Prop :=
  ∀ i order stack vs k, gather order stack = (.ptr s.loc :: args,vs) →
    Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    To p (.live (.invoke i name order :: k) stack m)
      (.live k (result :: vs) (Method.padded m cost))

structure Methods (p : Program) (d : Template) : Prop where
  size : ∀ {m s}, Layout m d s → Returns p m s d.sizeFn [] 1 (.num d.capacity)
  slot : ∀ {m s j}, Layout m d s → j < d.capacity →
    Returns p m s d.slotFn [.num j] 2 (.loc (s.addr j))
  atRef : ∀ {α : Type} {m s} {E : Element α} {xs x} {j : Nat},
    Layout m d s → Handles m d s E xs → Snapshot m s E xs → xs[j]? = some x →
    Returns p m s d.atFn [.num j] 2 (.loc (E.loc x))

variable {p : Program} {m : Memory} {s : Site} {d : Template} {n : Names}
  {arg : Method.Arg} {name : String} {result : Ty} {e : Expr} {v : Value}
  {α : Type} {E : Element α} {xs : List α} {x : α} {j : Nat}

private theorem observe (h : Layout m d s) (valid : arg.valid m)
    (direct : isVirtual name = false)
    (defn : p.funcs.find? (·.name == name) =
      some ⟨name,Source.receiver d :: arg.params,result,Source.ret e,false⟩)
    (eval : Eval p e (Method.body d.cls s.loc arg m) v (Method.body d.cls s.loc arg m)) :
    Returns p m s name arg.values arg.cost v := by
  intro i order stack vs k hd phase room
  obtain ⟨b,obj,live,_⟩ := h.root
  refine (Method.enter (arg := arg) (cls := d.cls) direct defn phase h.runtime room valid
    obj.mostDerived (obj.checkCall (.inl live)) obj.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((Arguments.ret eval).trans ?_))
  refine (Arguments.jumpScope rfl).trans ?_
  exact To.step (u := .live (.leave :: k) (v::vs) (Method.frame d.cls s.loc arg m))
    rfl rfl Method.leave


theorem size (checked : Checked p d n) (h : Layout m d s) :
    Returns p m s d.sizeFn [] 1 (.num d.capacity) := by
  let e := cpp_select% (returned (Framework.Sites.function n.site (Source.size d)))
  refine observe (arg := .none) (result := .int) (e := e) h trivial d.size_direct checked.size ?_
  have good : literal e.info d.capacity = .num d.capacity := by
    change convert .int d.capacity = _
    have ok := arithmetic_int (n := d.capacity) (by have := checked.capacity.2; unfold Fits; omega)
    simp [arithmetic] at ok
    split at ok <;> simp_all
  rw [← good]
  exact Eval.lit

theorem slot (checked : Checked p d n) (h : Layout m d s) (bound : j < d.capacity) :
    Returns p m s d.slotFn [.num j] 2 (.loc (s.addr j)) := by
  let e := cpp_select% (returned (Framework.Sites.function n.site (Source.slot d n.offset)))
  refine observe (arg := .val n.offset j) (result := d.ptr) (e := e) h trivial d.slot_direct checked.slot ?_
  obtain ⟨b,direct,_,f,find,bind⟩ := h.root
  obtain ⟨c,cell⟩ := h.data
  have move := h.storage.transport (Method.prior (cls := d.cls) (a := s.loc)
    (arg := .val n.offset j) h.storage.bound) (Method.runtime h.runtime)
  exact move.index (h.size.symm ▸ bound)
    (eval_read (Eval.member (direct.self checked.offset) (direct.inside.member find bind))
      (Method.slot cell) (by intro eq; cases eq)) (Method.val h.runtime)

theorem access (checked : Checked p d n) (h : Layout m d s) (ok : Handles m d s E xs)
    (read : Snapshot m s E xs) (atIndex : xs[j]? = some x) :
    Returns p m s d.atFn [.num j] 2 (.loc (E.loc x)) := by
  let fn := Framework.Sites.function n.site (Source.atRef d n.index)
  let e := cpp_select% (returned fn)
  let arg := Method.Arg.val n.index j
  let mid := Method.body d.cls s.loc arg m
  refine observe (arg := arg) (result := d.type) (e := e) h trivial d.at_direct checked.atRef ?_
  obtain ⟨b,cell⟩ := read j x atIndex
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [ok.length] at bound
  have loaded : Eval p (cpp_select% (descend e [0,0])) mid (.ptr (E.loc x)) mid := by
    obtain ⟨_,direct,_,_,find,bind⟩ := h.root
    obtain ⟨_,data⟩ := h.data
    have move := h.storage.transport (Method.prior (cls := d.cls) (a := s.loc)
      (arg := arg) h.storage.bound) (Method.runtime h.runtime)
    refine eval_read (move.index (h.size.symm ▸ bound) ?_ (Method.val h.runtime))
      (Method.slot cell) (by intro eq; cases eq)
    exact eval_read (Eval.member (direct.self checked.index) (direct.inside.member find bind))
      (Method.slot data) (by intro eq; cases eq)
  have inside : Handles mid d s E xs :=
    ok.preserve (fun _ lt _ => Method.prior lt) (Method.runtime h.runtime)
  exact Eval.cast (Eval.dereference loaded (inside.project atIndex).designate) (by decide) rfl

theorem methods (checked : Checked p d n) : Methods p d :=
  ⟨size checked,slot checked,access checked⟩

theorem original {δ : Symbols} (h : Matches p d δ) : Methods p d :=
  methods (n := ⟨δ.index, δ.offset, id⟩)
    ⟨h.shape.index,h.shape.offset,h.capacity,h.record,h.size,h.atRef,h.slot⟩

end Theseus.Applications.Slots
