import Theseus.Library.IntList.PushFrame

/-! The assignment's right operand performs the whole new-expression.
The head is then selected in the extended store. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {xs : List Node} {x : Int} {p : Program}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}

private theorem assign_after {l r : Expr} {a : Addr} {b : Block} {g : Nat} {t : Ty} {v w : Value}
    (rhs : Eval p r m v out) (lhs : Eval p l out (.loc a) out)
    (slot : Slot out a b g t .live w) : Eval p (.binary i "=" l r) m (.loc a) (put out a b v) := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  refine (rhs _ _).trans ((lhs _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i "=" true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty "=" (.loc a) v = .ok (put out a b v, .loc a) := by
    simp [binaryOp,show isAssign "=" = true by rfl,slot.modifiable,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

private theorem argument (h : Ready m s xs) :
    Eval p (Source.readVar "17:28" "d5" .int) (build m s xs x).mem.enter
      (.num x) (build m s xs x).mem.enter := by
  let mem := (build m s xs x).mem.enter
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have name : mem.lookup "d5" = .ok (.loc d) := by
    simp [mem,build,localMem,Method.body,Method.frame,Method.scope,pushArg,Method.Arg.names,
      Memory.enter,Memory.lookup,List.findSome?,List.lookup,d]
    rfl
  have slot : Slot mem d (Method.param .int (.num x)) 0 .int .live (.num x) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.runtime⟩
    simp only [mem,d,build,localMem,Method.body,Method.frame,pushArg,Method.Arg.attach,Memory.enter,
      Array.getElem?_push,Array.size_push,↓reduceIte]
  exact eval_read (Eval.var name) slot (by intro eq; cases eq)

theorem allocate_node (link : Header.Linked library p) (h : Ready m s xs)
    (space : m.blocks.size + 8 ≤ 2^31) :
    Eval p Source.makeNode (build m s xs x).mem.enter (.ptr (newNode m x).loc)
      (build m s xs x).allocated.enter := by
  have nz : (build m s xs x).node.root ≠ 0 := by simp [build.node,newNode]
  have env := (Environment.frame (arg := pushArg x) h (by change "d5" ≠ "this"; decide)).enter.enter
  have rt : (build m s xs x).mem.constantFloor = none := env.self.runtime
  have room : (build m s xs x).node.root + 6 ≤ 2^31 := by rw [build.node]; exact space
  rw [← build.node (s := s) (xs := xs)]
  exact Build.make link nz rt room (argument h) ((env.inside h (.inl rfl)).read _)

theorem push_body (link : Header.Linked library p) (h : Ready m s xs)
    (space : m.blocks.size + 8 ≤ 2^31) :
    To p (.live (Source.pushBody.map Instr.exec ++ k) vs (localMem s (pushArg x) m))
      (.live k vs (prepend (build m s xs x).allocated s xs (newNode m x))) := by
  have env := (build.env (x := x) h).enter
  have lhs := (env.inside h (.inl rfl)).field (p := p) "17:5"
  have write := assign_after (i := Source.info "17:5" ptrTy .lvalue)
    (allocate_node link h space) lhs (env.slot h.field)
  let inner := Expr.binary (Source.info "17:5" ptrTy .lvalue) "=" (Source.head "17:5") Source.makeNode
  refine To.step (u := .live (.eval (.cleanup (Source.info "17:5" ptrTy .lvalue) inner) ::
    .drop :: k) vs (localMem s (pushArg x) m)) rfl rfl ?_
  refine To.step (u := .live (.eval inner :: .leave :: .drop :: k) vs (build m s xs x).mem.enter)
    rfl rfl ?_
  exact (write _ _).trans ((Arguments.leave rfl).trans (Segment.one rfl rfl))

theorem push (link : Header.Linked library p) (h : Ready m s xs)
    (hd : gather order stack = ([.ptr s.loc,.num x],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 8 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live k (.unit :: vs) (pushed m s xs x)) := by
  refine (start (arg := pushArg x) (ss := Source.pushBody) (result := .void) (safe := false)
    h (.inl rfl) rfl (Source.push_def link) hd dispatch
    (by change m.blocks.size + 2 ≤ 2^31; omega) trivial).trans ?_
  refine (push_body link h space).trans ?_
  let mem := prepend (build m s xs x).allocated s xs (newNode m x)
  refine (Arguments.leave (m := mem) rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs) mem.leave) rfl rfl ?_
  rw [← push_leave h]
  apply Arguments.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have scopes : mem.leave.scopes = Method.scope (pushArg x) m.blocks.size :: m.scopes := rfl
  simp [Memory.actions,scopes,Method.scope,empty]

end Theseus.Library.IntList
