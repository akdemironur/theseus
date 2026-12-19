import Theseus.Library.Concurrent.CellMethod
import Theseus.Library.Concurrent.Protocol
import Theseus.Library.Reverse.ClientCleanup

/-! Derive the final value from the commit count, independently of the
order of the two threads. Both return events must precede teardown. -/
noncomputable section
namespace Theseus.Library.Concurrent.Cell
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {loc : Guard.Loc} {n x : Int} {m : Memory} {γ : GName}
    {ws : Workers Unit Int} {h : Log Unit Int}

def advance : Nat → Int → Int
  | 0, x => x
  | k+1, x => advance k (next x)

theorem count (tr : Trace (source loc n) (model n) ws h x) :
    advance (remaining ws) x = next (next n) := by
  induction tr with
  | empty => rfl
  | call _ idle todo ih => rwa [remaining_call idle todo]
  | @commit ws h x t op a z y _ wait result ih =>
    have changed : y = next x := (congrArg Prod.snd result).symm
    rw [remaining_wait wait a z,advance] at ih
    rwa [changed]
  | ret _ replied ih => rwa [remaining_ret replied]

theorem finished {O A : Type} {w : Workers O A} (complete : ∀ t, (w t).complete) :
    remaining w = 0 := by
  simp [remaining,Worker.due,(complete false).1,(complete false).2,
    (complete true).1,(complete true).2]

theorem joined (tr : Trace (source loc n) (model n) ws h x)
    (complete : ∀ t, (ws t).complete) : x = next (next n) := by
  have final := count tr
  rwa [finished complete,advance] at final

theorem init (ok : Fits n) :
    world γ {} ⊢ |==> (∃ m,
      ⌜To p (source loc n).setup (.live [] [] m) ∧
        (model n).room (remaining (source loc n).workers) m⌝ ∗
      resources.both γ (model n).start (source loc n).workers m) := by
  have start : world γ {} ⊢ heap γ site.before :=
    of_scalar.trans (heap.transport (fun _ _ h => h) rfl)
  have alloc : heap γ site.before ⊢ |==> (heap γ (state n) ∗
      owner γ site.addr.block .auto .int 1 ∗ slice γ site.addr 0 [n]) :=
    Automatic.Site.intIssue (s:=site) (γ:=γ) (z:=n) (by decide) rfl
  have run := Automatic.Site.declareInt (s:=site) (p:=p) (loc:=loc 22 15)
    (by decide) (by decide) ok [] []
  simp only [slice] at alloc
  simp only [Resources.both,resources,model]
  iintro W
  ihave W := start $$ W
  imod alloc $$ W with ⟨W,A,X,-⟩
  imodintro
  iexists state n
  iframe
  ipureintro
  exact ⟨⟨run,by change 2 + 0 * _ + 0 ≤ 2^31; rw [Nat.zero_mul]; decide⟩,ok,rfl⟩

theorem footprint (x : Int) :
    Reverse.Client.Footprint (state x) [site.addr.block] := by
  refine ⟨⟨[(site.id,site.addr)],rfl⟩,?_⟩
  intro j b present
  have size : j < 2 := (Array.getElem?_eq_some_iff.mp present).choose
  have eq : j = site.addr.block := by
    change j = 1
    by_cases empty : j = 0
    · subst j; cases present
    · omega
  subst j
  cases Option.some.inj (Option.some.inj (present.symm.trans (live x).present))
  exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩

def last : Code := [.jump .ret,.endCall "main" .int]

theorem finish :
    To p ((source loc n).finish (state x))
      (.live last [.num x] (state x).leave) := by
  have result : Eval p (read (loc 27 10) site.id) (state x) (.num x) (state x) :=
    Eval.load (Eval.var rfl) (live x)
  exact (Arguments.ret result).trans (Arguments.jumpScope rfl)

/-- The live boundary is after the scope exit and before the main return. -/
theorem cleanup :
    resources.both γ x ws m ⊢ |==> (⌜To p ((source loc n).finish m)
        (.live last [.num x] m.leave) ∧ Reverse.Client.Empty m.leave ∧ m.leave.scopes = [{}]⌝ ∗
      heap γ m.leave) := by
  have free : heap γ (state x) ∗ (owner γ site.addr.block .auto .int 1 ∗
      slice γ site.addr 0 [x] ∗ emp) ⊢
      |==> (heap γ (state x).leave ∗
        ⌜Reverse.Client.Empty (state x).leave ∧ (state x).leave.scopes = [{}]⌝) :=
    Reverse.Client.cleanup (objects:=[(site.addr.block,[x])]) (footprint x)
  simp only [slice] at free
  simp only [Resources.both,resources]
  iintro ⟨W,⟨%h,X⟩,-,-,A⟩
  obtain ⟨_,rfl⟩ := h
  imod free $$ [$W $A $X] with ⟨W,%clean⟩
  imodintro
  iframe
  ipureintro
  exact ⟨finish,clean⟩

def post (n : Int) (_ : Log Unit Int) (z : Int) := z = next (next n)

theorem returnRule (tr : Trace (source loc n) (model n) ws h x)
    (complete : ∀ t, (ws t).complete) :
    resources.both γ x ws m ⊢ wp p ((source loc n).finish m) []
      (results (post n h) (fun _ => False)) := by
  have final := joined tr complete
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup (p:=p) (loc:=loc) (n:=n) $$ H with ⟨%facts,W⟩
  obtain ⟨steps,_,scopes⟩ := facts
  have none : m.leave.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  have exit := steps.trans (Arguments.mainReturn none)
  imodintro
  iapply exit.wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  exact final

end Theseus.Library.Concurrent.Cell
