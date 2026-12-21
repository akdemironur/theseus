import tests.framework.pure.LinkedRoom
import Theseus.Library.IntList.ReverseStep

/-! Reconstruct the method from the primitive step. The loop invariant
counts all the holes left by earlier iteration locals. Resetting the
counter after a leave would give the wrong final memory. -/
namespace Theseus.Tests.LinkedReverse
open Library Library.IntList Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs ys : List Node} {holes : Nat}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

private abbrev test := loopTest Source.revTest (.block Source.revSteps) .skip

theorem loop (h : Turn m s xs ys) (g : Guarded m)
    (space : m.blocks.size + 2 + holes + xs.length ≤ 2^31) :
    Stable p (.live (test ++ .exec (Source.assign "35:5" (Source.head "35:5")
        (Source.readVar "35:12" "d8")) :: .leave :: k) vs (stage m s ys holes))
      (.live k vs (outer (stitch m s xs ys) s (holes+xs.length+1))) := by
  induction xs generalizing m ys holes with
  | nil =>
    have env := stage.env (holes := holes) (ys := ys) h.pending
    have check := (env.ready h.pending).chain.stable_ne (p := p) (env.guard g)
      (env.inside h.pending (.inl rfl)) "29:12" "29:20"
    refine (check _ _).trans ((Stable.choose (b := false) rfl).trans ?_)
    exact (publish_head h _ _).trans stage.leave
  | cons n xs ih =>
    have env := stage.env (holes := holes) (ys := ys) h.pending
    have check := (env.ready h.pending).chain.stable_ne (p := p) (env.guard g)
      (env.inside h.pending (.inl rfl)) "29:12" "29:20"
    refine (check _ _).trans ((Stable.choose (b := true) rfl).trans ?_)
    obtain ⟨free,left⟩ := LinkedRoom.debit (z := xs.length) space (Nat.le_refl _)
    refine (reverse_step h free _ _).trans ?_
    let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
      (Source.readVar "35:12" "d8")) :: .leave :: k
    refine Stable.step (rest := .exec .skip :: rest) (ws := vs) rfl rfl ?_
    have shift : holes + (xs.length+1) = holes + 1 + xs.length := by
      rw [← Nat.add_assoc,Nat.add_right_comm]
    rw [stitch,List.length_cons,shift]
    refine (Stable.Exec.skip _ _).trans (ih h.step (h.flip_writes.dead 0 g) ?_)
    rw [h.flip_writes.size,← Nat.add_assoc _ holes 1]
    exact left

theorem stable (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    Stable p (.live (.invoke i reverseName order :: k) stack m)
      (.live k (.unit :: vs) (reversed m s xs)) := by
  have reserved : m.blocks.size + 1 + (xs.length + 1) ≤ 2^31 := by
    rw [← Nat.add_assoc,Nat.add_right_comm]
    exact space
  obtain ⟨free,left⟩ := LinkedRoom.debit reserved (Nat.le_refl _)
  have active := h.layout.active (.inl rfl)
  refine (Method.stable_enter rfl (Source.reverse_def link) dispatch h.runtime
    (Nat.le_of_lt free) active.mostDerived active.checkCall active.recordName hd).trans ?_
  refine Stable.seq.trans (Stable.block.trans ?_)
  have room : (base m s).blocks.size < 2^31 := by
    rw [frame_size]
    exact free
  have beginLoop : Stable.Exec p (Source.localPtr "d8" (Source.null "28:25"))
      (base m s).enter (stage m s [] 0) :=
    PointerLocal.stable_declare room (Environment.frame (arg := .none) h trivial).nz (stable_null _)
  refine (beginLoop _ _).trans ?_
  let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
    (Source.readVar "35:12" "d8")) :: exitCode reverseName .void k
  refine Stable.step (rest := rest) (ws := vs) rfl rfl ?_
  refine (loop h.turn g left).trans ?_
  rw [Nat.zero_add]
  refine Stable.step (rest := .leave :: .barrier :: k) (ws := .unit :: vs) ?_ rfl ?_
  · change [fallthrough reverseName .void (.barrier :: k) vs _] = _
    simp [fallthrough,show reverseName ≠ "main" by decide]
    rfl
  exact Method.stable_leave.trans (Stable.one rfl rfl .refl)

theorem path (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    To p (.live (.invoke i reverseName order :: k) stack m)
      (.live k (.unit :: vs) (reversed m s xs)) :=
  (stable link h g hd dispatch space).to

theorem silent {u v : State} (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31)
    (prior : Stable.Before p (.live k (.unit :: vs) (reversed m s xs))
      (.live (.invoke i reverseName order :: k) stack m) u)
    (before : u ≠ .live k (.unit :: vs) (reversed m s xs)) (go : Step p .all u v) :
    AllocationTrace.observe u v = [] :=
  (stable link h g hd dispatch space).silent prior before go

#print axioms loop
#print axioms stable
#print axioms path
#print axioms silent

end Theseus.Tests.LinkedReverse
