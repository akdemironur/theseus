import Theseus.Library.Mini.HistoryCall

/-! The statement returns to its continuation in either direction.
Rollback is observed inside the statement, then the handler consumes
both the copied code and the original exception. -/
noncomputable section
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def tail (id : String) (k : Code) (vs : Stack) := Instr.drop :: .leave :: .handler (Catch.arm id []) vs :: k

def Free (m : Memory) (k : Code) :=
  ∀ j, m.blocks.size ≤ j → held (Catch.object j) k = false

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m out : Memory} {s : Site} {q u : State} {b c : Budget} {a : Op}
  {k : Code} {vs : Stack} {e : Expr} {d j : Nat} {value : Value} {x : Int} {id : String}
  {w : Word} {Φ : Post} {R : Assertion} {word : Word}

def Continue (p : Program) (γ : GName) (v : View) (pv : PlanView) (s : Site) (m : Memory)
    (q : State) (b : Budget) (a : Op) (k : Code) (vs : Stack) (w : Word)
    (Φ : Post) (R : Assertion) :=
  ∀ {out u c r d}, Step m.blocks.size a q b u c r → Effect m out s q u d → d ≤ 9*q.size+27 →
    Ready v pv s out u c → iprop(heap γ out ∗ usingPlan v pv γ s u c ∗ R ⊢
      wp p (.live k vs out) (w ++ r.events) Φ)

theorem normal (ready : Ready v pv s m q b)
    (step : Step m.blocks.size a q b u c ⟨.returned value,word⟩)
    (effect : Effect m.enter out s q u d) (bound : d ≤ 9*q.size+26)
    (live : v.live s u out) (plan : pv.live u.plan out)
    (next : Continue p γ v pv s m q b a k vs w Φ R) :
    heap γ out ∗ usingPlan v pv γ s u c ∗ R ⊢
      wp p (.live (tail id k vs) (value :: vs) out) (w ++ word) Φ := by
  let final : Memory := ⟨out.blocks,m.scopes⟩
  have rt : final.constantFloor = none := v.runtime (m := m) ready.vector
  have empty : out.actions = [] := by simp only [Memory.actions,effect.added.scopes,Memory.enter];rfl
  have leave : out.leave = final := by simp only [Memory.leave,effect.added.scopes,Memory.enter];rfl
  have path : To p (.live (tail id k vs) (value :: vs) out) (.live k vs final) := by
    refine To.step (u := .live (.leave :: .handler (Catch.arm id []) vs :: k) vs out)
      rfl rfl ((Arguments.leave empty).trans ?_)
    rw [leave]; exact Segment.one rfl rfl
  have after : Ready v pv s final u c :=
    ⟨v.extend live (fun _ _ _ => rfl) rt,pv.extend plan (fun _ _ _ => rfl) rt,
      step.legal ready.budget,effect.drop.added.dead _ ready.zero⟩
  have keep : heap γ out ⊢ heap γ final := heap.transport (fun _ _ h => h) rt
  apply path.wp
  iintro ⟨H,V,F⟩
  ihave W := keep $$ H
  have resume := next step effect.drop (by omega) after
  dsimp only at resume
  iapply resume $$ [$W $V $F]

theorem rollback (spec : Spec p v pv borrow) (ready : Ready v pv s m q b)
    (step : Step m.blocks.size a q b q c (fail x word))
    (effect : Grow.RolledBack m.enter out q.plan d j x)
    (bound : d ≤ 9*q.size+26) (room : m.blocks.size+9*q.size+27 ≤ 2^31)
    (live : v.live s q out) (plan : pv.live q.plan out) (free : Free m k)
    (next : Continue p γ v pv s m q b a k vs w Φ R) :
    heap γ out ∗ usingPlan v pv γ s q c ∗ Catch.rights γ j x ∗ R ⊢
      wp p (.live (.propagate (Catch.object j) :: tail id k vs) vs out) (w ++ word) Φ := by
  let active := Catch.active m out id x
  let final := Catch.cleaned m out active j
  have rt := v.runtime (m := m) ready.vector
  have sz : out.blocks.size = m.blocks.size+d := effect.effect.size
  have fresh : m.blocks.size ≤ j := effect.fresh
  have low := (Array.getElem?_eq_some_iff.mp ready.zero).choose
  have lt := (Array.getElem?_eq_some_iff.mp effect.error).choose
  have nz : j ≠ 0 := by omega
  have seen := Changes.refl active (fun _ => False)
  have done := Catch.balance effect.effect fresh effect.error seen
  have after : Effect m final s q q (d+1) :=
    ⟨rfl,⟨done.scopes,done.size,done.dead,
      fun l small no => done.same l small (fun pl => no (.inr pl)),
      fun l lo hi _ => done.holes l lo hi _root_.id⟩,
      fun _ hit no => (no hit).elim,fun _ hit no => (no hit).elim⟩
  have prior (l : Nat) (own : q.touches s l) : final.blocks[l]? = out.blocks[l]? := by
    have small := spec.bound ready.vector own
    exact (Dynamic.released_other _ (by omega)).trans
      ((Catch.done_other (by omega)).trans (Catch.kept (by omega)))
  have finalRT : final.constantFloor = none := rt
  have current : Ready v pv s final q c :=
    ⟨v.extend live (fun l _ own => prior l own) finalRT,
     pv.extend plan (fun l _ own => prior l (.inr own)) finalRT,
     step.legal ready.budget,after.added.dead _ ready.zero⟩
  apply To.wp (Catch.enter effect.effect.scopes effect.error nz (by omega)
    (id := id) (ss := []) (vs := vs) (k := k) rfl)
  apply To.wp (Catch.exit effect.error seen (free j fresh))
  apply BIBase.Entails.trans _ wp_update
  iintro ⟨H,V,E,F⟩
  imod Catch.ticket (id := id) (x := x) (out := out) (by omega) rt $$ H with ⟨H,L⟩
  imod Catch.consume nz rt effect.error seen $$ [$H $L $E] with H
  imodintro
  have resume := next step after (by omega) current
  dsimp only [fail] at resume
  iapply resume $$ [$H $V $F]

end Theseus.Library.Mini.History
