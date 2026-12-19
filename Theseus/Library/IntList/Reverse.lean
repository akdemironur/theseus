import Theseus.Library.IntList.ReverseStep

/-! An arbitrary number of iterations, with the exact private storage
cost. The final chain is the reverse of the original chain including
node identities, even when several payloads are equal. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs ys : List Node} {holes : Nat}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

private abbrev test := loopTest Source.revTest (.block Source.revSteps) .skip

theorem reverse_loop (h : Turn m s xs ys) (g : Guarded m)
    (space : m.blocks.size + 2 + holes + xs.length ≤ 2^31) :
    To p (.live (test ++ .exec (Source.assign "35:5" (Source.head "35:5")
        (Source.readVar "35:12" "d8")) :: .leave :: k) vs (stage m s ys holes))
      (.live k vs (outer (stitch m s xs ys) s (holes+xs.length+1))) := by
  induction xs generalizing m ys holes with
  | nil =>
    have env := stage.env (holes := holes) (ys := ys) h.pending
    have check := (env.ready h.pending).chain.null_ne (p := p) (env.guard g)
      (env.inside h.pending (.inl rfl)) "29:12" "29:20"
    refine (check _ _).trans ((To.choose (b := false) rfl).trans ?_)
    exact (publish_head h _ _).trans stage.leave
  | cons n xs ih =>
    have env := stage.env (holes := holes) (ys := ys) h.pending
    have check := (env.ready h.pending).chain.null_ne (p := p) (env.guard g)
      (env.inside h.pending (.inl rfl)) "29:12" "29:20"
    refine (check _ _).trans ((To.choose (b := true) rfl).trans ?_)
    rw [List.length_cons] at space
    refine (reverse_step h (holes := holes) (by omega) _ _).trans ?_
    let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
      (Source.readVar "35:12" "d8")) :: .leave :: k
    refine To.step (u := .live (.exec .skip :: rest) vs
      (stage (flip m s n xs ys) s (n::ys) (holes+1))) rfl rfl ?_
    rw [stitch,List.length_cons,show holes+(xs.length+1) = holes+1+xs.length by omega]
    exact (Exec.skip _ _).trans (ih h.step (h.flip_writes.dead 0 g)
      (by rw [h.flip_writes.size]; omega))

theorem reverse (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    To p (.live (.invoke i reverseName order :: k) stack m)
      (.live k (.unit :: vs) (reversed m s xs)) := by
  refine (start (arg := .none) (ss := Source.revBody) (result := .void) (safe := true)
    h (.inl rfl) rfl (Source.reverse_def link) hd dispatch
    (by change m.blocks.size + 1 ≤ 2^31; omega) trivial).trans ?_
  have room : (base m s).blocks.size < 2^31 := by
    simp only [base,frame_size,Method.Arg.cost]
    omega
  have beginLoop : Exec p (Source.localPtr "d8" (Source.null "28:25"))
      (base m s).enter (stage m s [] 0) :=
    PointerLocal.declare room (Environment.frame (arg := .none) h trivial).nz (eval_null _)
  refine (beginLoop _ _).trans ?_
  let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
    (Source.readVar "35:12" "d8")) :: exitCode reverseName .void k
  refine To.step (u := .live rest vs (stage m s [] 0)) rfl rfl ?_
  refine (reverse_loop h.turn g space).trans ?_
  rw [Nat.zero_add]
  exact finish_void (fn := reverseName) (by decide)

end Theseus.Library.IntList
