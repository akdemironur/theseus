import Theseus.Library.Concurrent.CellSyntax

/-! The worker can update only the protected integer. The main thread
retains the allocation ticket until both joins have completed. -/
noncomputable section
namespace Theseus.Library.Concurrent.Cell
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def resources : Resources Int where
  shared γ x m := iprop(⌜Fits x ∧ m = state x⌝ ∗ integer γ site.addr 0 x)
  localOwn _ _ _ := iprop(emp)
  frame γ := owner γ site.addr.block .auto .int 1

theorem exclusive {γ : GName} {x y : Int} {m u : Memory} :
    resources.shared γ x m ∗ resources.shared γ y u ⊢ False := by
  simp only [resources]
  iintro ⟨⟨-,X⟩,⟨-,Y⟩⟩
  iapply Indexed.exclusive $$ [$X $Y]

variable {p : Program} {x : Int}

theorem fits_next (ok : Fits x) : Fits (next x) := by
  unfold Fits at *
  unfold next
  split <;> omega

theorem live (x : Int) : HasInt (state x) site.addr (site.liveInt x) x :=
  ⟨by decide,rfl,site.present _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slot (x : Int) :
    Slot (state x) site.addr (site.liveInt x) 0 .int .live (.num x) :=
  ⟨by decide,site.present _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩

theorem set (x y : Int) :
    putInt (state x) site.addr (site.liveInt x) y = state y := by
  simp [putInt,state,Automatic.Site.install,Automatic.Site.addr,Array.setIfInBounds,
    Array.set_push]
  rfl

def frame (m : Memory) := (bindRef m parameter.id site.addr).enter

/-- The two launch statements resolve the same scalar, even when a
worker has already committed before the second start. -/
theorem launch (p : Program) (loc : Guard.Loc) (t : Bool) (x : Int) (k : Code) (vs : Stack) :
    ∃ e i, (sync loc)[t.toNat]? = some (.eval e) ∧
      To p (.live (.eval e :: k) vs (state x))
        (.live (.invoke i (if t then "_Z12start_secondRi" else "_Z11start_firstRi") [0] :: k)
          (.loc site.addr :: vs) (state x)) := by
  have actual (pos : String) :
      Eval p (.var ⟨.int,.lvalue,pos⟩ site.id) (state x) (.loc site.addr) (state x) :=
    Eval.var rfl
  cases t
  · exact ⟨_,_,rfl,Arguments.call1.trans (actual (loc 23 15) _ _)⟩
  · exact ⟨_,_,rfl,Arguments.call1.trans (actual (loc 24 16) _ _)⟩

theorem enter_ok (loc : Guard.Loc) (x : Int) :
    enter loc (state x) =
      .live [.eval (workerCall loc),.leave,.leave] [] (frame (state x)) := by
  have main : (state x).lookup site.id = .ok (.loc site.addr) := rfl
  have bind : bindParam (state x).enter parameter (.loc site.addr) =
      .ok (bindRef (state x) parameter.id site.addr) := bind_reference (live x) _
  simp only [enter,main,Bind.bind,Except.bind,bind]
  rfl

theorem call {loc : Guard.Loc} {n : Int} (spec : Spec p) (ok : Fits x) (t : Bool) (op : Unit) :
    To p ((source loc n).enter t op (state x)) (.live [] [.num (next x)] (state (next x))) := by
  change To p (enter loc (state x)) _
  rw [enter_ok]
  have h := (live x).bindRef parameter.id
  have steps := spec h (h.canonical rfl) ok (callInfo loc) [.leave,.leave] []
  have after : putInt (frame (state x)) site.addr (site.liveInt x) (next x) =
      frame (state (next x)) := congrArg frame (set x (next x))
  unfold frame at after
  rw [after] at steps
  have arg : Eval p (.var ⟨.int,.lvalue,loc 13 8⟩ parameter.id)
      (frame (state x)) (.loc site.addr) (frame (state x)) := Eval.var (lookup_ref ..)
  refine Arguments.call1.trans ((arg _ _).trans (steps.trans ?_))
  exact (Arguments.leave rfl).trans (Arguments.leave rfl)

theorem method {loc : Guard.Loc} {n : Int} (spec : Spec p) :
    Implements p (source loc n).toInterface (model n) resources := by
  intro γ m x t op old _ _
  simp only [resources,model]
  iintro ⟨W,⟨%h,X⟩,-⟩
  obtain ⟨ok,rfl⟩ := h
  have update : heap γ (state x) ∗ integer γ site.addr 0 x ⊢
      |==> (heap γ (state (next x)) ∗ integer γ site.addr 0 (next x)) := by
    rw [← set x (next x)]
    exact Indexed.write (slot x) trivial
  imod update $$ [$W $X] with ⟨W,X⟩
  imodintro
  iexists .num (next x),state (next x)
  iframe
  ipureintro
  exact ⟨⟨call spec ok t op,rfl,Nat.le_refl _⟩,fits_next ok,rfl⟩

end Theseus.Library.Concurrent.Cell
