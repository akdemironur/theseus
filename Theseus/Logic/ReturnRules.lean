import Theseus.Logic.Arguments

/-! Rules for the continuation of a call initializing an integer local,
including return past a handler, exceptional cleanup and catch by value. -/

namespace Theseus.Logic.Arguments

variable {p : Program} {m mid out : Memory} {i : Info} {e : Expr} {v : Value}
  {s : Stmt} {ss : List Stmt} {hs : Handlers} {k rest : Code} {vs saved : Stack}
  {a : Addr} {id : String} {ex : ExceptionObject}

theorem block : To p (.live (.exec (.block ss) :: k) vs m)
    (.live (ss.map Instr.exec ++ .leave :: k) vs m.enter) := Segment.one rfl rfl

theorem seq : To p (.live (.exec (.seq ss) :: k) vs m)
    (.live (ss.map Instr.exec ++ k) vs m) := Segment.one rfl rfl

theorem attempt : To p (.live (.exec (.attempt s hs) :: k) vs m)
    (.live (.exec s :: .handler hs vs :: k) vs m) := Segment.one rfl rfl

theorem initInt (h : m.initScalar a v = .ok out) :
    To p (.live (.initLocal i ⟨id, .int, false⟩ a :: k) (v :: vs) m)
      (.live k vs out) := by
  refine Segment.one ?_ rfl
  change [finishLocal i ⟨id, .int, false⟩ a k (v :: vs) m] = _
  simp [finishLocal, pop, h, Bind.bind, Except.bind, Pure.pure, Except.pure, checked]

theorem declLit {n : Int}
    (space : m.reserveLocal ⟨id, .int, false⟩ = .ok (mid,a))
    (write : mid.initScalar a (literal i n) = .ok out) :
    To p (.live (.exec (.decl ⟨id, .int, false⟩ (.lit i n)) :: k) vs m)
      (.live k vs out) := by
  refine To.step (u := .live (.eval (.lit i n) :: .initLocal i ⟨id,.int,false⟩ a :: k) vs mid)
    ?_ rfl (To.step rfl rfl (initInt write))
  change [startLocal ⟨id,.int,false⟩ (.lit i n) k vs m] = _
  simp [startLocal, arrayType, space, Expr.info]

theorem declCall {f : String} {args : List Expr}
    (space : m.reserveLocal ⟨id, .int, false⟩ = .ok (out,a)) :
    To p (.live (.exec (.decl ⟨id, .int, false⟩ (.call i f args)) :: k) vs m)
      (.live (.eval (.call i f args) :: .initLocal i ⟨id,.int,false⟩ a :: k) vs out) := by
  refine Segment.one ?_ rfl
  change [startLocal ⟨id,.int,false⟩ (.call i f args) k vs m] = _
  simp [startLocal, arrayType, space, Expr.info]

theorem ret (h : Eval p e m v out) :
    To p (.live (.exec (.ret (some e)) :: k) vs m)
      (.live (.jump .ret :: k) (v :: vs) out) := To.step rfl rfl (h _ _)

theorem leave (empty : m.actions = []) :
    To p (.live (.leave :: k) vs m) (.live k vs m.leave) := by
  refine To.step (u := .live (.expire :: k) vs m) ?_ rfl (Segment.one rfl rfl)
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode, empty]

theorem jumpScope (empty : m.actions = []) :
    To p (.live (.jump .ret :: .leave :: k) vs m)
      (.live (.jump .ret :: k) vs m.leave) :=
  To.step rfl rfl (leave empty)

/-- A return successfully leaving the try body bypasses the handler. -/
theorem bypass : To p (.live (.jump .ret :: .handler hs saved :: .leave :: k) vs m)
    (.live (.leave :: .jump .ret :: k) vs m) := Segment.one rfl rfl

theorem mainReturn {n : Int} (empty : m.actions = []) :
    To p (.live [.jump .ret, .endCall "main" .int] [.num n] m) (.final (.normal n)) :=
  To.step rfl rfl ((leave empty).trans (Segment.one rfl rfl))

/-- The pending initializer is abandoned before the handler is entered. -/
theorem propagate (next : nextUnwind ex k = .cleanup [.leave] rest)
    (empty : m.actions = []) :
    To p (.live (.propagate ex :: k) vs m)
      (.live (.propagate ex :: rest) vs m.leave) := by
  refine To.step ?_ rfl (leave empty)
  change [(dispatch p (.propagate ex) k vs m).2] = _
  simp [dispatch, next]

theorem catchInt (ty : ex.ty = .int) (read : m.load ex.loc = .ok v)
    (bind : m.enter.bind id false v (some .int) = .ok out) :
    To p (.live (.propagate ex :: .handler [(some ⟨id,.int,false⟩,s)] saved :: k) vs m)
      (.live (.exec s :: .leave :: .endCatch ex :: k) saved out) := by
  refine Segment.one ?_ rfl
  change [(dispatch p (.propagate ex) (.handler [(some ⟨id,.int,false⟩,s)] saved :: k) vs m).2] = _
  simp [dispatch, nextUnwind, ty, show (Ty.int == Ty.int) = true from rfl, catchException, read, bindParam, bind,
    Bind.bind, Except.bind]

theorem endCaught (release : releaseException ex (.jump .ret :: k) vs m =
    .live (.jump .ret :: k) vs out) :
    To p (.live (.jump .ret :: .endCatch ex :: k) vs m)
      (.live (.jump .ret :: k) vs out) := by
  refine To.step (u := .live (.endCatch ex :: .jump .ret :: k) vs m) rfl rfl (Segment.one ?_ rfl)
  change [releaseException ex (.jump .ret :: k) vs m] = _
  rw [release]

end Theseus.Logic.Arguments
