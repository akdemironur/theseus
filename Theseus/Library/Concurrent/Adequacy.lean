import Theseus.Library.Concurrent.WP

/-! Prefix adequacy for all interleavings. Allocate a single Theseus heap
world, invoke the caller once, and eliminate one later per actual step.
The execution, including its length, is arbitrary. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

local stepindex Nat

variable {g b : Machine O A} {n : Nat} {u : State} {h : Log O A}
  {es : List Race.Event}

theorem Verified.setup (good : Verified p c d r Q)
    (path : To p u (.live [] [] m)) (room : d.room (remaining c.workers) m) :
    r.both γ d.start c.workers m ⊢ layer p c d Q n (.setup u) := by
  induction n generalizing u with
  | zero => rw [layer]; iintro _; ipureintro; trivial
  | succ n ih =>
    rcases live_segment path with stop | ⟨i,k,vs,mem,rfl⟩
    · subst u
      refine layer.next ⟨_,.ready⟩ ?_
      intro b step
      cases step with
      | ready => exact (Invariant.allocate room).trans (Invariant.run good)
    · obtain ⟨b,move⟩ := live_progress p (i :: k) vs mem
      refine layer.next ⟨_,.prepare move⟩ ?_
      intro v step
      cases step with
      | prepare next => exact ih (onward path next)

theorem Verified.wp (good : Verified p c d r Q) (γ : GName) :
    initialWorld γ (initial p) ⊢ cwp p c d Q (.boot (initial p)) := by
  rw [good.entry]
  change world γ {} ⊢ _
  unfold cwp
  iintro H %n
  cases n with
  | zero => rw [layer]; ipureintro; trivial
  | succ n =>
    iapply layer.next (P := world γ {}) (g := .boot c.main)
      (p := p) (c := c) (d := d) (Q := Q) (n := n) ⟨_,.boot .block⟩ ?_ $$ H
    intro b run
    cases run with
    | boot =>
      refine BIBase.Entails.trans ?_ layer.update
      iintro W
      imod good.init γ $$ W with ⟨%m,%built,H⟩
      imodintro
      iapply good.setup built.1 built.2 $$ H

private theorem walk {φ : Prop} (path : Path p c g b)
    (last : ∃ n k : Nat, iprop(layer p c d Q n b ⊢ ▷^[k] ⌜φ⌝)) :
    ∃ n k : Nat, iprop(layer p c d Q n g ⊢ ▷^[k] ⌜φ⌝) := by
  induction path with
  | refl => exact last
  | @snoc u b _ step ih =>
    obtain ⟨n,k,post⟩ := last
    apply ih
    refine ⟨n+1,k+1,?_⟩
    rw [layer]
    refine (bupd_mono (PROP := Assertion) (Q := iprop(▷ ▷^[k] ⌜φ⌝)) ?_).trans bupd_elim
    iintro ⟨-,H⟩
    ispecialize H $$ %b %step
    inext
    iapply post $$ H

theorem cwp_sound (proof : ∀ γ, initialWorld γ (initial p) ⊢ cwp p c d Q (.boot (initial p)))
    (path : Path p c (.boot (initial p)) b) : Safe p c d Q b := by
  obtain ⟨n,k,reach⟩ := walk (d := d) (Q := Q) (φ := Safe p c d Q b) path ⟨1,0,by
    rw [layer]
    refine (bupd_mono (PROP := Assertion) (Q := iprop(⌜Safe p c d Q b⌝)) ?_).trans bupd_elim
    iintro ⟨H,-⟩
    iexact H⟩
  apply pure_soundness (PROP := Assertion)
  apply laterN_soundness (n := k)
  refine (show iprop(⊢ |==> ▷^[k] ⌜Safe p c d Q b⌝) from ?_).trans bupd_elim
  have alloc : ⊢ |==> ∃ γ, initialWorld γ (initial p) := by
    cases initial p <;> exact Logic.allocate _
  imod alloc with ⟨%γ,H⟩
  imodintro
  ihave P := proof γ $$ H
  unfold cwp
  iapply reach
  iapply P $$ %n

theorem Verified.adequacy (good : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) b) :
    Safe p c d Q b ∧ ¬Race.DataRace b.events :=
  ⟨cwp_sound good.wp path,path.raceFree⟩

theorem Verified.outcome (good : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.finish h es (.final (.normal z)))) : Q h z :=
  (good.adequacy path).1.2

theorem Verified.joined (good : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.finish h es u)) : Complete c d h :=
  (good.adequacy path).1.1

theorem Verified.prefix (good : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.running s)) :
    (∃ x, Trace c d s.workers s.log x ∧ Joined s) ∧ Enabled p c s ∧
      (∃ k vs m, s.current = .live k vs m) :=
  (good.adequacy path).1

end Theseus.Library.Concurrent
