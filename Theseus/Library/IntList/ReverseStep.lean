import Theseus.Library.IntList.Pop
import Theseus.Library.IntList.Turn

/-! The previous pointer lives for the whole loop. Its storage precedes
the holes left by shorter-lived iteration locals. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

abbrev base (m : Memory) (s : Site) := Method.frame cls s.loc .none m
abbrev prev (m : Memory) (s : Site) := PointerLocal.addr (base m s)
abbrev stage (m : Memory) (s : Site) (ys : List Node) (holes : Nat) :=
  Method.padded (localPtr (base m s) "d8" (top ys)) holes

variable {m : Memory} {s : Site} {xs ys zs : List Node} {holes g : Nat} {p : Program} {d a : Addr}
  {b : Block} {t : Ty} {v w : Value} {id : String} {k : Code} {vs : Stack} {n : Node}

theorem stage.env (h : Ready m s xs) : Environment m (stage m s ys holes) s :=
  ((Environment.frame (arg := .none) h trivial).place (id := "d8") (by decide) _).pad holes

theorem stage.commute (cell : Slot m d b g t .live v) :
    put (stage m s ys holes) d b w = stage (put m d b w) s ys holes := by
  have h : Slot (base m s) d b g t .live v :=
    cell.transport (Method.prior (arg := .none) (a := s.loc) (cls := cls)
      (Array.getElem?_eq_some_iff.mp cell.present).choose) cell.runtime
  unfold stage localPtr base
  rw [put_pad (PointerLocal.slot _ _ h),PointerLocal.commute _ _ _ h,put_frame cell]

theorem stage.slot (h : Ready m s xs) :
    Slot (stage m s ys holes) (prev m s) (PointerLocal.filled "d8" nodeTy (top ys))
      0 ptrTy .live (.ptr (top ys)) := by
  have env := stage.env (holes := holes) (ys := ys) h
  refine ⟨?_,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,env.self.runtime⟩
  · simp [prev,PointerLocal.addr,base,Method.Arg.cost]
  · have lt : (base m s).blocks.size < (localPtr (base m s) "d8" (top ys)).blocks.size := by
      rw [place_size]; omega
    exact (Object.holes_at lt holes).trans (by simp only [localPtr,PointerLocal.place,Array.getElem?_push,↓reduceIte])

theorem stage.name : (stage m s ys holes).lookup "d8" = .ok (.loc (prev m s)) := by
  simp [stage,Method.padded,localPtr,PointerLocal.place,Memory.lookup,List.lookup]
  rfl

theorem stage.updated (h : Ready m s xs) :
    put (stage m s ys holes) (prev m s) (PointerLocal.filled "d8" nodeTy (top ys)) (.ptr (top zs)) =
      stage m s zs holes := by
  have cell := stage.slot (s := s) (ys := ys) (holes := 0) h
  unfold stage
  rw [put_pad (m := localPtr (base m s) "d8" (top ys)) cell]
  simp [put,localPtr,PointerLocal.place,prev,PointerLocal.addr,Array.setIfInBounds,Array.set_push]
  rfl

private theorem padded_local (n : Nat) :
    (Method.padded (localPtr m id a) n).leave = Method.padded m (n+1) := by
  let bs := m.blocks.push (some (PointerLocal.filled id nodeTy a))
  have f : (Object.holes bs n)[m.blocks.size]? = some (some (PointerLocal.filled id nodeTy a)) :=
    (Object.holes_at (by simp [bs] : m.blocks.size < bs.size) n).trans (by simp [bs])
  have eq : (Object.holes bs n).setIfInBounds m.blocks.size none =
      Object.holes m.blocks (n+1) := by
    clear f
    induction n with
    | zero => simp [Object.holes,bs,Array.setIfInBounds,Array.set_push]
    | succ n ih =>
      have lt : m.blocks.size < (Object.holes bs n).size := by
        simp [Object.holes_size,bs]; omega
      rw [Object.holes,Object.holes]
      simpa [Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt] using
        congrArg (fun arr => arr.push none) ih
  change Method.release ⟨Object.holes bs n,m.scopes⟩ m.blocks.size = _
  have positive : (Object.holes bs n).size ≠ 0 := by simp [Object.holes_size,bs]
  unfold Method.release
  simp only [f,Memory.expire]
  cases size : (Object.holes bs n).size with
  | zero => contradiction
  | succ r =>
    rw [Memory.retire,f]
    exact congrArg (fun blocks => Memory.mk blocks m.scopes) eq

theorem stage.leave :
    Stable p (.live (.leave :: k) vs (stage m s ys holes))
      (.live k vs (outer m s (holes+1))) := by
  have eq := padded_local (id := "d8") (a := top ys) (m := base m s) holes
  have ptr : SameInventory (base m s) (localPtr (base m s) "d8" (top ys)) :=
    PointerLocal.inventory rfl
  refine Stable.leave ?_ eq ((ptr.trans Method.pad_inventory).symm.trans Method.pad_inventory)
  simp [Memory.actions,stage,Method.padded,localPtr,PointerLocal.place,Memory.noExits]

/-! One iteration transfers a node. The old link is consumed by the
head update before it is overwritten with the previous pointer. -/
abbrev iteration (m : Memory) (s : Site) (ys : List Node) (holes : Nat) (n : Node) :=
  localPtr (stage m s ys holes) "d9" n.loc

theorem iteration.name :
    (iteration m s ys holes n).lookup "d8" = .ok (.loc (prev m s)) := by
  simpa [iteration,localPtr,PointerLocal.place,Memory.lookup,List.findSome?,List.lookup] using
    (stage.name (m := m) (s := s) (ys := ys) (holes := holes))

theorem redirect (h : Ready m s xs) (node : NodeAt m n (top xs)) :
    Stable.Exec p (Source.assign "32:7" (Source.select "32:7" "d9" "d3") (Source.readVar "32:20" "d8"))
      (iteration m s ys holes n)
      (iteration (put m n.next (n.link (.ptr (top xs))) (.ptr (top ys))) s ys holes n) := by
  have env := stage.env (holes := holes) (ys := ys) h
  have inner := env.place (id := "d9") (by decide) (PointerLocal.filled "d9" nodeTy n.loc)
  have ext := node.transport (fun j own => inner.prior j (Nat.lt_of_le_of_lt own.2 node.layout.bound))
    inner.self.runtime
  have lhs := ext.stable_selected (p := p) "32:7" "d9" (PointerLocal.stable_read env.nz env.self.runtime)
  have prev := PointerLocal.slot "d9" (PointerLocal.filled "d9" nodeTy n.loc)
    (stage.slot (holes := holes) (ys := ys) h)
  unfold iteration localPtr
  rw [← stage.commute node.next,← PointerLocal.commute _ _ _ (env.slot node.next)]
  exact Stable.Exec.discard (Stable.eval_assign
    (Stable.eval_read (Stable.Eval.var iteration.name) prev (by intro eq; cases eq)) lhs ext.next)

theorem remember (h : Ready m s xs) :
    Stable.Exec p (Source.assign "33:7" (.var (Source.info "33:7" ptrTy .lvalue) "d8")
      (Source.readVar "33:14" "d9")) (iteration m s ys holes n) (iteration m s (n::ys) holes n) := by
  have env := stage.env (holes := holes) (ys := ys) h
  have cell := stage.slot (holes := holes) (ys := ys) h
  unfold iteration localPtr
  rw [← stage.updated (ys := ys) (zs := n::ys) h,← PointerLocal.commute _ _ _ cell]
  exact Stable.Exec.discard (Stable.eval_assign (PointerLocal.stable_read env.nz env.self.runtime)
    (Stable.Eval.var iteration.name) (PointerLocal.slot _ _ cell))

theorem stage.size : (stage m s ys holes).blocks.size = m.blocks.size + 2 + holes := by
  simp [stage,localPtr,base,Method.Arg.cost,Nat.add_assoc]

theorem reverse_step (h : Turn m s (n::xs) ys) (space : m.blocks.size + 2 + holes < 2^31) :
    Stable.Exec p (.block Source.revSteps) (stage m s ys holes)
      (stage (flip m s n xs ys) s (n::ys) (holes+1)) := by
  intro k vs
  have env := stage.env (holes := holes) (ys := ys) h.pending
  have space' : (stage m s ys holes).blocks.size < 2^31 := by rw [stage.size]; exact space
  have ne : "d9" ≠ "this" := by decide
  refine Stable.block.trans ?_
  refine (stable_save h.pending (.inl rfl) env space' ne "30:27" _ _).trans ?_
  refine (stable_move_head h.pending (.inl rfl) env ne "31:7" "31:14" _ _).trans ?_
  have update : advance (stage m s ys holes) s n xs =
      stage (advance m s n xs) s ys holes := stage.commute h.pending.headSlot
  rw [update]
  refine (redirect h.pending.advance h.pending.held _ _).trans ?_
  refine (remember h.step.pending _ _).trans ?_
  exact PointerLocal.stable_leave

theorem publish_head (h : Turn m s [] ys) :
    Stable.Exec p (Source.assign "35:5" (Source.head "35:5") (Source.readVar "35:12" "d8"))
      (stage m s ys holes) (stage (publish m s ys) s ys holes) := by
  have env := stage.env (holes := holes) (ys := ys) h.pending
  have head : Slot m s.field (s.member (.ptr .null)) 0 ptrTy .live (.ptr .null) := h.pending.field
  unfold publish
  rw [← stage.commute head]
  exact (env.inside h.pending (.inl rfl)).stable_write "35:5"
    (Stable.eval_read (Stable.Eval.var stage.name) (stage.slot h.pending) (by intro eq; cases eq))

end Theseus.Library.IntList
