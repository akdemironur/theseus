import Theseus.Library.Unique.Field

/-! Linked default and pointer constructors. The pointer field has a
live value before the body runs. Only a successful return registers
the named destructor on the completed object. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {m : Memory} {arg : Method.Arg} {n : Nat}
  {i : Info} {k : Code} {vs : Stack} {q : Point} {fn : String} {e : Expr}

namespace Fresh
private theorem publish (h : Pending f m) (q : Point) (n : Nat) :
    (Method.padded (f.initialized m q) n).onExit dtorName (.loc f.loc) = f.published m q n := by
  have lt : f.bs.size < (f.initialized m q).blocks.size := by
    simp [initialized,stage]; exact Nat.lt_succ_of_lt h.bound
  have present : (Method.padded (f.initialized m q) n).blocks[f.loc.block]? =
      some (some (f.building m)) := (Object.holes_at lt n).trans (h.stage_root _)
  have scopes : (Method.padded (f.initialized m q) n).scopes = f.named :: f.rest := h.scopes
  simp only [Memory.onExit,Memory.markLive,present,scopes]
  change Memory.mk ((Object.holes (f.initialized m q).blocks n).setIfInBounds f.bs.size
    (some (f.site m).header)) (f.scheduled :: f.rest) = _
  rw [overwrite_holes lt]
  simp [published,initialized,stage,Array.setIfInBounds,Array.set_push,h.bound,
    Nat.lt_succ_of_lt h.bound]

theorem complete (h : Pending f m) (notMain : fn ≠ "main") (target : Target m q)
    (cost : n = 0 ∨ arg.cost = 1) :
    To p (.live (f.fieldTail i fn k) vs
        (Method.padded (Method.frame cls f.loc arg (f.initialized m q)) n))
      (.live k vs (f.published m q (n+arg.cost))) := by
  let post := Method.padded (f.initialized m q) (n+arg.cost)
  let frame := Method.padded (Method.frame cls f.loc arg (f.initialized m q)) n
  let rest := Instr.barrier :: .drop :: f.next i k
  have leave : To p (.live (.leave :: rest) (.unit :: vs) frame) (.live rest (.unit :: vs) post) := by
    rcases cost with rfl | one
    · unfold post
      rw [Nat.zero_add]
      exact Method.leave (a := f.loc) (arg := arg) (cls := cls)
    · unfold post
      rw [one]
      exact Method.leave_padded one _
  refine Arguments.block.trans ((To.leave rfl).trans ?_)
  refine To.step (u := .live (.leave :: rest) (.unit :: vs) frame) ?_ rfl ?_
  · change [fallthrough fn .void rest vs frame] = _
    simp [fallthrough,notMain]
    rfl
  refine leave.trans (barrier.trans ?_)
  refine To.step (u := .live (f.next i k) vs post) rfl rfl ?_
  refine (To.register dtorName (.loc f.loc)).trans ?_
  unfold post
  rw [publish h]
  refine Segment.one ?_ rfl
  have ready := h.published_ready target (n+arg.cost)
  have phase : (f.published m q (n+arg.cost)).phaseAt f.bs.size = some .live := by
    have atRoot : (f.published m q (n+arg.cost)).blocks[f.bs.size]? =
        some (some (f.site m).header) := ready.layout.header
    simp [Memory.phaseAt,h.nz,atRoot]
    rfl
  have same : (Value.loc f.loc == Value.loc f.loc) = true := by
    change ((f.bs.size == f.bs.size) && true) = true
    simp
  change [finishLocal i f.binding f.loc k (.loc f.loc :: vs) _] = _
  simp only [finishLocal,pop,checked,phase,same,binding,ty,Bind.bind,Except.bind,
    show f.loc.block = f.bs.size from rfl]
  rfl

theorem prepare (simple : ∀ (k : Code) (vs : Stack), evalField none Source.data e k vs m =
      .live (.eval e :: .initField e.info none Source.data :: k) vs m) :
    To p (.live (.exec (.fieldInit Source.data e) :: k) vs m)
      (.live (.eval e :: .initField e.info none Source.data :: k) vs m) := by
  refine To.step (u := .live (.evalField none Source.data e :: k) vs m) rfl rfl ?_
  exact Segment.one (congrArg (fun s => [s]) (simple k vs)) rfl

private theorem readArgument (h : Pending f m) (q : Point) :
    let frame := Method.frame cls f.loc (.pointer "d1" (pointAddr q)) (f.started m)
    Eval p (Source.readVar "7:45" "d1") frame (ptr q) frame := by
  intro frame
  let a : Addr := ⟨(f.started m).blocks.size+1,0⟩
  have name : frame.lookup "d1" = .ok (.loc a) := by
    simp [frame,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup,a]
    rfl
  have runtime : frame.constantFloor = none := Method.runtime (arg := .pointer "d1" (pointAddr q))
    (m := f.started m) (a := f.loc) (cls := cls) h.runtime
  have slot : Slot frame a (Method.param (.ptr .int) (ptr q)) 0 (.ptr .int) .live (ptr q) :=
    ⟨Nat.succ_ne_zero _,by simp only [a,frame,Method.frame,Method.Arg.attach,
      Array.getElem?_push,Array.size_push,↓reduceIte,point_ptr q],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,ptr_shape q,runtime⟩
  exact eval_read (Eval.var name) slot (ptr_readable q)

end Fresh

theorem empty (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, To p (.live (f.emptyTail i k) vs m) (.live k vs out) ∧
      Created f m out 2 (fun _ => False) ∧ Ready out (f.site m) none := by
  refine ⟨f.published m none 1,?_,h.created none 1,h.published_ready (q := none) trivial 1⟩
  refine (Fresh.launch (fn := emptyName) (arg := .none) (e := Source.null "6:30")
    (vs := vs) (order := []) link h type (Source.empty_def link) (.inl rfl) rfl trivial room).trans ?_
  refine (Fresh.prepare (by intros; rfl)).trans ((eval_null "6:30" _ _).trans ?_)
  refine (Fresh.store (n := 0) (arg := .none) h trivial).trans ?_
  exact Fresh.complete h (by decide) trivial (.inl rfl)

theorem adopt (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (target : Target m q) (room : m.blocks.size + 3 ≤ 2^31) :
    ∃ out, To p (.live (f.tail i adoptName k) (ptr q :: vs) m) (.live k vs out) ∧
      Created f m out 3 (fun _ => False) ∧ Ready out (f.site m) q := by
  refine ⟨f.published m q 2,?_,h.created q 2,h.published_ready target 2⟩
  let arg := Method.Arg.pointer "d1" (pointAddr q)
  have hd : gather [0] (ptr q :: vs) = (arg.values,vs) := by rw [point_ptr q]; rfl
  refine (Fresh.launch (fn := adoptName) (arg := arg) (e := Source.readVar "7:45" "d1")
    link h type (Source.adopt_def link) (.inr (.inl rfl)) hd trivial room).trans ?_
  refine (Fresh.prepare (by intros; rfl)).trans ((Fresh.readArgument h q _ _).trans ?_)
  refine (Fresh.store (n := 0) (arg := arg) h (by change "d1" ≠ "this"; decide)).trans ?_
  exact Fresh.complete h (by decide) target (.inl rfl)

end Theseus.Library.Unique
