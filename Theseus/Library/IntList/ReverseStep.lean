import Theseus.Library.IntList.Previous

/-! One iteration transfers a node. The old link is consumed by the
head update before it is overwritten with the previous pointer. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

abbrev iteration (m : Memory) (s : Site) (ys : List Node) (holes : Nat) (n : Node) :=
  localPtr (stage m s ys holes) "d9" n.loc

variable {m : Memory} {s : Site} {xs ys : List Node} {holes : Nat} {p : Program} {n : Node}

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
