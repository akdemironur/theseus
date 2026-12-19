import Theseus.Logic.Heap
import Theseus.Logic.Branches

/-! Single-threaded Iris weakest precondition. A program configuration
is indexed by the full machine state. We keep its code, values and store
together because C++ unwinding observes the continuation. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI OFE RollbackTrace
local stepindex Nat
local bi (IProp CppGF)

abbrev Word := List Event
abbrev Post := Word → Outcome → Assertion

def pre (p : Program) (Φ : Post) (W : State → Word → Assertion)
    (s : State) (w : Word) : Assertion :=
  match s with
  | .final o => iprop(|==> Φ w o)
  | .live .. => iprop(|==> (⌜∃ t, Step p .all s t⌝ ∗
      ∀ t, ⌜Step p .all s t⌝ -∗ ▷ W t (w ++ observe s t)))

instance (p : Program) (Φ : Post) : Contractive (pre p Φ) where
  distLater_dist {n x y h} s w := by
    cases s with
    | final => exact .rfl
    | live =>
      simp only [pre]
      refine BIUpdate.bupd_ne.ne ?_
      refine BI.sep_ne.ne .rfl ?_
      refine BI.forall_ne (fun t => BI.wand_ne.ne .rfl ?_)
      exact Contractive.distLater_dist fun j lt => h j lt t _

def wp (p : Program) (s : State) (w : Word) (Φ : Post) : Assertion :=
  fixpoint (pre p Φ) s w

variable {p : Program} {s t : State} {w v : Word} {Φ : Post} {o : Outcome}
  {P : Assertion} {k : Code} {vs : Stack} {m : Memory}

theorem wp_unfold : wp p s w Φ = pre p Φ (fun t v => wp p t v Φ) s w :=
  congrArg (· s w) (fixpoint_unfold (f := (pre p Φ).toContractiveHom))

theorem wp_update : (|==> wp p s w Φ) ⊢ wp p s w Φ := by
  rw [wp_unfold]
  cases s <;> simp only [pre] <;> exact bupd_trans

theorem wp_end (h : P ⊢ Φ w o) : P ⊢ wp p (.final o) w Φ := by
  rw [wp_unfold]
  exact h.trans bupd_intro

theorem live_progress (p : Program) (k : Code) (vs : Stack) (m : Memory) :
    ∃ t, Step p .all (.live k vs m) t := by
  rcases progress p (.live k vs m) with ⟨o,h⟩ | ⟨_,t,h⟩
  · cases h
  · exact ⟨_, step_sound h⟩

theorem wp_next (h : ∀ t, Step p .all (.live k vs m) t →
    P ⊢ wp p t (w ++ observe (.live k vs m) t) Φ) :
    P ⊢ wp p (.live k vs m) w Φ := by
  rw [wp_unfold]
  simp only [pre]
  iintro H
  imodintro
  isplitr
  · ipureintro; exact live_progress ..
  iintro %t %ht
  inext
  iapply h t ht $$ H

/-- A local rule derived independently of the user's postcondition
can be used with any Iris continuation. -/
theorem Segment.wp (path : Segment p s t v) (rest : P ⊢ Logic.wp p t (w ++ v) Φ) :
    P ⊢ Logic.wp p s w Φ := by
  induction path generalizing w with
  | refl => simpa using rest
  | next obs _ ih =>
    apply wp_next
    intro u step
    rw [obs u step]
    apply ih u step
    rwa [List.append_assoc]

theorem To.wp (path : To p s t) (rest : P ⊢ Logic.wp p t w Φ) :
    P ⊢ Logic.wp p s w Φ :=
  Segment.wp path (w := w) (by simpa using rest)

def allowed (Q : Int → Prop) (T : String → Prop) : Outcome → Prop
  | .normal n => Q n
  | .terminated r => T r
  | .fault _ => False

def results (Q : Int → Prop) (T : String → Prop) : Post :=
  fun _ o => iprop(⌜allowed Q T o⌝)

def initialWorld (γ : GName) : State → Assertion
  | .live _ _ m => world γ m
  | .final _ => world γ {}

def VerifiedMain (p : Program) (Q : Int → Prop) (T : String → Prop) : Prop :=
  ∀ γ, initialWorld γ (initial p) ⊢ wp p (initial p) [] (results Q T)

/-- One modality per supplied transition, including transitions with
no observation. No execution budget enters the logic. -/
theorem wp_walk {φ : Prop} (path : Walk p .all s v (.final o))
    (post : Φ (w ++ v) o ⊢ ⌜φ⌝) :
    ∃ n : Nat, iprop(wp p s w Φ ⊢ ▷^[n] ⌜φ⌝) := by
  generalize he : State.final o = t at path
  induction path generalizing w with
  | refl =>
    subst_vars
    refine ⟨0, ?_⟩
    rw [wp_unfold]
    simp only [List.append_nil] at post
    exact (bupd_mono post).trans bupd_elim
  | @cons s t u v step _ ih =>
    obtain ⟨n,hn⟩ := ih (w := w ++ observe s t) (by rwa [List.append_assoc]) he
    refine ⟨n+1, ?_⟩
    cases s with
    | final => cases step
    | live =>
      rw [wp_unfold]
      simp only [pre]
      refine (bupd_mono (PROP := Assertion) (Q := iprop(▷ ▷^[n] ⌜φ⌝)) ?_).trans bupd_elim
      iintro ⟨-, H⟩
      ispecialize H $$ %t %step
      inext
      iapply hn $$ H

theorem closed_post {φ : Prop}
    (h : ∀ γ, initialWorld γ (initial p) ⊢ wp p (initial p) [] Φ)
    (path : Walk p .all (initial p) v (.final o)) (post : Φ v o ⊢ ⌜φ⌝) : φ := by
  obtain ⟨n,hn⟩ := wp_walk (w := []) path post
  apply pure_soundness (PROP := Assertion)
  apply laterN_soundness (n := n)
  refine (show iprop(⊢ |==> ▷^[n] ⌜φ⌝) from ?_).trans bupd_elim
  have alloc : ⊢ |==> ∃ γ, initialWorld γ (initial p) := by
    cases initial p <;> exact allocate _
  imod alloc with ⟨%γ,H⟩
  imodintro
  iapply (h γ).trans hn $$ H

theorem observed (h : Reaches p .all s t) : ∃ v, Walk p .all s v t := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | cons hs _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨_, .cons hs hv⟩

theorem adequacy {Q : Int → Prop} {T : String → Prop}
    (h : VerifiedMain p Q T) (s : State) (path : Reaches p .all (initial p) s) :
    match s with
    | .live .. => ∃ t, Step p .all s t
    | .final (.normal n) => Q n
    | .final (.terminated r) => T r
    | .final (.fault _) => False := by
  cases s with
  | live => exact live_progress ..
  | final o =>
    obtain ⟨v,hv⟩ := observed path
    have result := closed_post (φ := allowed Q T o) h hv .rfl
    cases o <;> exact result

theorem VerifiedMain.outcome {Q : Int → Prop} {T : String → Prop}
    (h : VerifiedMain p Q T) (path : OutcomeOf p o) : allowed Q T o := by
  obtain ⟨_, reach, fin⟩ := path
  cases fin
  have good := adequacy h _ reach
  cases o <;> exact good

theorem VerifiedMain.only {z : Int}
    (h : VerifiedMain p (· = z) (fun _ => False)) (path : OutcomeOf p o) :
    o = .normal z := by
  have good := h.outcome path
  cases o with
  | normal n => exact congrArg Outcome.normal good
  | _ => exact False.elim good

end Theseus.Logic
