import Theseus.Library.Search.CursorState

/-! Cursor calls share the call frame, reference argument and return
protocol. Lookup of an operator and evaluation of its body stay with
the selected definition. -/
namespace Theseus.Library.Search.OperatorCall
open Logic Logic.Iter Logic.Indexed

variable {p : Program} {m : Memory} {d : Template} {δ : Symbols}
  {s u : CursorSite} {b c z y : Block} {pos stop : Position} {arg : Method.Arg}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {result : Ty} {fn : String} {v : Value} {ss : List Stmt}

theorem begin (h : CursorAt m d s pos b c)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver d :: arg.params,result,.seq [.block ss],false⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + arg.cost ≤ 2^31)
    (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ .leave :: .endCall fn result :: k) vs
        (Method.body d.cls s.loc arg m)) := by
  refine (Method.enter (arg := arg) (cls := d.cls) (code := .seq [.block ss])
    plain defn phase h.object.runtime room valid h.object.mostDerived
    (h.object.checkCall (.inl h.live)) h.object.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem finish :
    To p (.live (.jump .ret :: .leave :: .endCall fn result :: k) (v::vs)
        (Method.body d.cls s.loc arg m))
      (.live k (v::vs) (Method.padded m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (v::vs) (Method.frame d.cls s.loc arg m))
    rfl rfl Method.leave

theorem compare_expr {lhs rhs : Expr} {x y : Addr} {out : Memory}
    (self : Eval p lhs m (.ptr x) m) (other : Eval p rhs m (.loc y) m)
    (invoke : ∀ order stack, gather order stack = ([.ptr x,.loc y],vs) →
      To p (.live (.invoke i fn order :: k) stack m) (.live k (v::vs) out)) :
    To p (.live (.eval (.call i fn [lhs,rhs]) :: k) vs m) (.live k (v::vs) out) :=
  Arguments.call2 (C := fun s => To p s (.live k (v::vs) out))
    (fun _ _ step tail => step.trans tail)
    (Segment.next (w := []) (v := []) (fun _ _ => rfl)) self other invoke

theorem negate {x y : Nat} :
    To p (.live (.unary i "!" false :: k) (boolean (x == y) :: vs) m)
      (.live k (boolean (x != y) :: vs) m) := by
  have op : unaryOp m i.ty "!" false (boolean (x == y)) =
      .ok (m,boolean (x != y)) := by
    change unaryOp m i.ty "!" false (boolean (x == y)) = .ok (m,boolean (!(x == y)))
    cases x == y <;> rfl
  refine Segment.one ?_ rfl
  change [applyUnary i "!" false k (boolean (x == y) :: vs) m] = _
  simp [applyUnary,pop,checked,op,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Theseus.Library.Search.OperatorCall
