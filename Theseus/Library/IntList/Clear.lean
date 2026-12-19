import Theseus.Library.IntList.ClearStep
import Theseus.Library.IntList.Drain

namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs : List Node} {phase : Phase} {j holes : Nat}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

private abbrev test := loopTest Source.clearTest (.block Source.clearSteps) .skip

theorem clear_loop (h : Ready m s xs phase) (ok : phase = .live ∨ phase = .destroying)
    (g : Guarded m) (space : m.blocks.size + 1 + holes + xs.length ≤ 2^31) :
    To p (.live (test ++ k) vs (outer m s holes).enter)
      (.live k vs (outer (drain m s xs) s (holes+xs.length)).enter) := by
  induction xs generalizing m holes with
  | nil =>
    have env := ((Environment.frame (arg := .none) h trivial).pad holes).enter
    have check := (env.ready h).chain.null_ne (p := p) (env.guard g) (env.inside h ok) "38:12" "38:20"
    exact (check _ _).trans (To.choose (b := false) rfl)
  | cons n xs ih =>
    have env := ((Environment.frame (arg := .none) h trivial).pad holes).enter
    have check := (env.ready h).chain.null_ne (p := p) (env.guard g) (env.inside h ok) "38:12" "38:20"
    refine (check _ _).trans ((To.choose (b := true) rfl).trans ?_)
    rw [List.length_cons] at space
    refine (clear_step h ok (holes := holes) (by omega) _ _).trans ?_
    refine To.step (u := .live (.exec .skip :: (test ++ k)) vs
      (outer (detach m s n xs) s (holes+1)).enter) rfl rfl ?_
    rw [drain,List.length_cons,show holes+(xs.length+1) = holes+1+xs.length by omega]
    exact (Exec.skip _ _).trans (ih h.detach (h.detach_guard g) (by rw [detach.size]; omega))

theorem clear (link : Header.Linked library p) (h : Ready m s xs phase)
    (ok : phase = .live ∨ phase = .destroying) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 + xs.length ≤ 2^31) :
    To p (.live (.invoke i clearName order :: k) stack m)
      (.live k (.unit :: vs) (cleared m s xs)) := by
  refine (start (arg := .none) (ss := Source.clearBody) (result := .void) (safe := true)
    h ok rfl (Source.clear_def link) hd dispatch (by change m.blocks.size + 1 ≤ 2^31; omega)
    trivial).trans ?_
  refine To.step (u := .live (test ++ exitCode clearName .void k) vs
    (outer m s 0).enter) rfl rfl ?_
  refine (clear_loop h ok g space).trans ?_
  rw [Nat.zero_add]
  exact (Arguments.leave rfl).trans (finish_void (fn := clearName) (by decide))

end Theseus.Library.IntList
