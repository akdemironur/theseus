import PropagationCases
import AuxiliaryReverse
import Theseus.Library.IntList.Reverse

/-! The rank decreases on the exact typed reverse step. The inferred
paid-slot balance gives the private storage bound at every step and
the final retirement count. Reuse the independently proved restoring
transaction with its synthesized ticket equation. -/
namespace Theseus.Tests.PropagationReverse
open Framework Framework.Propagation Logic Logic.Indexed Library Library.IntList PropagationCases

variable {m : Memory} {s : Site} {xs ys all : List Node} {holes : Nat}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {arm : Propagation.Method}

def view (all xs ys : List Node) (holes : Nat) : Point :=
  ⟨all.length,all.length-xs.length,ys.length,holes⟩

structure Valid (arm : Propagation.Method) (all xs ys : List Node) (holes : Nat) : Prop where
  linear : holds (proposal .reverse arm).facts (view all xs ys holes)
  identity : xs.reverse ++ ys = all.reverse

theorem balance (h : Valid arm all xs ys holes) : holes + xs.length = all.length := by
  have paid : holes = 1*ys.length :=
    ((PropagationCases.checked .reverse arm).read h.linear).slots
  have len : xs.length + ys.length = all.length := by simpa using congrArg List.length h.identity
  omega

theorem advance {x : Node} (h : Valid arm all (x::xs) ys holes) :
    Valid arm all xs (x::ys) (holes+1) ∧
      rank (view all xs (x::ys) (holes+1)) < rank (view all (x::xs) ys holes) := by
  have before := balance h
  rw [List.length_cons] at before
  have go : Propagation.allowed (profile .reverse) (view all (x::xs) ys holes) .back := by
    change all.length - (xs.length+1) < all.length
    omega
  have link : move (profile .reverse) (view all (x::xs) ys holes) =
      view all xs (x::ys) (holes+1) := by
    have x : all.length-(xs.length+1)+1 = all.length-xs.length := by omega
    exact congrArg (fun i => Point.mk all.length i (ys.length+1) (holes+1)) x
  have step := (PropagationCases.checked .reverse arm).step h.linear go
  rw [link] at step
  exact ⟨⟨step.1,(reverse_progress x xs ys).symm.trans h.identity⟩,step.2⟩

abbrev test := loopTest Source.revTest (.block Source.revSteps) .skip

theorem anchor : turnSite.statement = .loop Source.revTest (.block Source.revSteps) .skip true := rfl

theorem executeTurn {m : Memory} {s : Site} {xs ys all : List Node} {holes : Nat}
    {p : Program} {k : Code} {vs : Stack} {arm : Propagation.Method}
    (state : Valid arm all xs ys holes) (h : Turn m s xs ys) (g : Guarded m)
    (space : m.blocks.size + 2 + all.length ≤ 2^31) :
    Stable p (.live (test ++ .exec (Source.assign "35:5" (Source.head "35:5")
        (Source.readVar "35:12" "d8")) :: .leave :: k) vs (stage m s ys holes))
      (.live k vs (outer (stitch m s xs ys) s (all.length+1))) := by
  have env := stage.env (holes := holes) (ys := ys) h.pending
  have check := (env.ready h.pending).chain.stable_ne (p := p) (env.guard g)
    (env.inside h.pending (.inl rfl)) "29:12" "29:20"
  have paid := balance state
  cases xs with
  | nil =>
    have eq : holes = all.length := paid
    subst holes
    refine (check _ _).trans ((Stable.choose (b := false) rfl).trans ?_)
    exact (publish_head h _ _).trans stage.leave
  | cons n xs =>
    refine (check _ _).trans ((Stable.choose (b := true) rfl).trans ?_)
    rw [List.length_cons] at paid
    refine (reverse_step h (holes := holes) (by omega) _ _).trans ?_
    let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
      (Source.readVar "35:12" "d8")) :: .leave :: k
    refine Stable.step (rest := .exec .skip :: rest) (ws := vs) rfl rfl ?_
    rw [stitch]
    exact (Stable.Exec.skip _ _).trans (executeTurn (advance state).1 h.step
      (h.flip_writes.dead 0 g) (by rw [h.flip_writes.size]; omega))
termination_by rank (view all xs ys holes)
decreasing_by subst_vars; exact (advance state).2

theorem stable (arm : Propagation.Method) (link : Header.Linked library p)
    (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    Stable p (.live (.invoke i reverseName order :: k) stack m)
      (.live k (.unit :: vs) (reversed m s xs)) := by
  have init : Valid arm xs xs [] 0 := by
    refine ⟨?_,List.append_nil _⟩
    simpa [view,Propagation.start] using (PropagationCases.checked .reverse arm).init xs.length
  have active := h.layout.active (.inl rfl)
  refine Library.Method.stable_enter rfl (Source.reverse_def link) dispatch h.runtime
    (by omega) active.mostDerived active.checkCall active.recordName hd |>.trans ?_
  refine Stable.seq.trans (Stable.block.trans ?_)
  have room : (base m s).blocks.size < 2^31 := by
    simp only [base,frame_size,Library.Method.Arg.cost]
    omega
  have beginLoop : Stable.Exec p (Source.localPtr "d8" (Source.null "28:25"))
      (base m s).enter (stage m s [] 0) :=
    PointerLocal.stable_declare room (Environment.frame (arg := .none) h trivial).nz (stable_null _)
  refine (beginLoop _ _).trans ?_
  let rest := test ++ .exec (Source.assign "35:5" (Source.head "35:5")
    (Source.readVar "35:12" "d8")) :: exitCode reverseName .void k
  refine Stable.step (rest := rest) (ws := vs) rfl rfl ?_
  refine (executeTurn init h.turn g space).trans ?_
  refine Stable.step (rest := .leave :: .barrier :: k) (ws := .unit :: vs) ?_ rfl ?_
  · change [fallthrough reverseName .void (.barrier :: k) vs _] = _
    simp [fallthrough,show reverseName ≠ "main" by decide]
    rfl
  exact Library.Method.stable_leave.trans (Stable.one rfl rfl .refl)

noncomputable section
open Iris Iris.BI ChainView
local bi (IProp CppGF)

theorem operation (arm : Propagation.Method) (link : Header.Linked library p) :
    Applications.Nodes.Offers p .reverse := by
  intro γ m s xs k vs ordinary live _ room i order args given
  have extract : heap γ m ∗ (concrete.own γ s xs ∗ Action.reverse.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,C,-⟩
    iapply representation.ready live.1 $$ [$W $C]
  apply Rule.inspect extract
  intro h
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  apply Rule.lift (exit := .value .unit) (out := reversed m s xs)
    (stable arm link h live.2.1 given (ordinary m _) (by omega)).to
  have transaction := AuxiliaryReverse.update (γ := γ) h
  rw [own_eq] at transaction
  dsimp only [post,concrete,Action.result,Action.next,Action.input,Action.output]
  iintro ⟨W,R,X⟩
  imod transaction $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.reverse.live (h.reverse_effect.dead 0 live.2.1),h.reverse_effect⟩
end
#print axioms operation
end Theseus.Tests.PropagationReverse
