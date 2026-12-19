import Theseus.Logic.Action
import Theseus.Logic.ReturnRules
import Theseus.Logic.ManyRules

/-! Iris composition at source boundaries. A returned value and a
propagating exception both bypass the remaining statement. This uses a
one-step simulation because jumping over an instruction costs no extra
transition. The proof retains the exact observation word. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI RollbackTrace CoreLife
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {k l : Code} {vs : Stack} {m : Memory}
    {P R : Assertion} {Q : Ensures} {s t : Stmt} {e : Expr} {w : Word} {Φ : Post}

private theorem wp_sync
    (same : outgoing p (.live k vs m) = outgoing p (.live l vs m))
    (obs : ∀ u, observe (.live k vs m) u = observe (.live l vs m) u) :
    wp p (.live k vs m) w Φ ⊢ wp p (.live l vs m) w Φ := by
  rw [wp_unfold, wp_unfold (s := .live l vs m)]
  simp only [pre]
  apply bupd_mono
  iintro ⟨-,H⟩
  isplitr
  · ipureintro; exact live_progress ..
  iintro %u %step
  have orig : Step p .all (.live k vs m) u := by
    rw [← mem_outgoing, same]
    exact mem_outgoing.mpr step
  rw [← obs u]
  iapply H $$ %u %orig

def sequencePost (M : Memory → Word → Assertion) (Q : Ensures) : Ensures
  | .fall => M
  | .value _ => fun _ _ => iprop(False)
  | e => Q e

theorem StmtWP.seq {M : Memory → Word → Assertion}
    (first : StmtWP γ p s m P (sequencePost M Q))
    (next : ∀ mid u, StmtWP γ p t mid (M mid u) (fun e out v => Q e out (u ++ v))) :
    StmtWP γ p (.seq [s,t]) m P Q := by
  intro k vs w Φ
  apply To.wp (Arguments.seq (ss := [s,t]))
  apply Triple.use (Triple.frame (first (.exec t :: k) vs) (cont γ p k vs Q w Φ))
  intro exit mid u
  cases exit with
  | fall =>
    simp only [resume, sequencePost]
    iintro ⟨W,H,K⟩
    iapply next mid u k vs (w ++ u) Φ
    iframe W H
    unfold cont
    iintro %exit %out %v W H
    rw [List.append_assoc]
    iapply K $$ %exit %out %(u ++ v) W H
  | value =>
    simp only [sequencePost]
    iintro ⟨-,%bad,-⟩
    contradiction
  | ret v =>
    simp only [resume, sequencePost]
    apply BIBase.Entails.trans _ (wp_sync (k := .jump .ret :: k) (l := .jump .ret :: .exec t :: k) rfl (fun _ => rfl))
    unfold cont
    iintro ⟨W,H,K⟩
    ispecialize K $$ %(.ret v) %mid %u W H
    simp only [resume]
    iexact K
  | raised ex =>
    simp only [resume, sequencePost]
    apply BIBase.Entails.trans _ (wp_sync (k := .propagate ex :: k) (l := .propagate ex :: .exec t :: k) rfl (fun _ => rfl))
    unfold cont
    iintro ⟨W,H,K⟩
    ispecialize K $$ %(.raised ex) %mid %u W H
    simp only [resume]
    iexact K

def returnPost (Q : Ensures) : Ensures
  | .value v => Q (.ret v)
  | .raised ex => Q (.raised ex)
  | _ => fun _ _ => iprop(False)

theorem StmtWP.ret (expr : ExprWP γ p e m P (returnPost Q)) :
    StmtWP γ p (.ret (some e)) m P Q := by
  intro k vs w Φ
  apply To.wp (Segment.one (t := .live (.eval e :: .jump .ret :: k) vs m) rfl rfl)
  apply Triple.use (Triple.frame (expr (.jump .ret :: k) vs) (cont γ p k vs Q w Φ))
  intro exit mid u
  cases exit with
  | value v =>
    simp only [returnPost]
    unfold cont
    iintro ⟨W,H,K⟩
    ispecialize K $$ %(.ret v) %mid %u W H
    simp only [resume]
    iexact K
  | raised ex =>
    simp only [resume, returnPost]
    apply BIBase.Entails.trans _ (wp_sync (k := .propagate ex :: k) (l := .propagate ex :: .jump .ret :: k) rfl (fun _ => rfl))
    unfold cont
    iintro ⟨W,H,K⟩
    ispecialize K $$ %(.raised ex) %mid %u W H
    simp only [resume]
    iexact K
  | _ =>
    simp only [returnPost]
    iintro ⟨-,%bad,-⟩
    contradiction

theorem StmtWP.branch {b : Bool}
    (test : Eval p e m (boolean b) m)
    (yes : b = true → StmtWP γ p s m P Q)
    (no : b = false → StmtWP γ p t m P Q) :
    StmtWP γ p (.branch e s t) m P Q := by
  intro k vs w Φ
  refine To.wp (To.step (u := .live (.eval e :: .choose e.info [.exec s] [.exec t] :: k) vs m)
    rfl rfl ((test _ _).trans (To.choose (b := b) (by cases b <;> rfl)))) ?_
  cases b
  · exact no rfl k vs w Φ
  · exact yes rfl k vs w Φ

theorem StmtWP.frame (stmt : StmtWP γ p s m P Q) (R : Assertion) :
    StmtWP γ p s m iprop(P ∗ R) (fun e out v => iprop(Q e out v ∗ R)) :=
  fun k vs => Triple.frame (stmt k vs) R

theorem ExprWP.frame (expr : ExprWP γ p e m P Q) (R : Assertion) :
    ExprWP γ p e m iprop(P ∗ R) (fun e out v => iprop(Q e out v ∗ R)) :=
  fun k vs => Triple.frame (expr k vs) R

end Theseus.Logic
