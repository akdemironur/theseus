import Theseus.Logic.GuardFrames

/-! The guard owns its saved member. It names the external integer
without acquiring a second permission to write it. Parameter ownership
is issued and revoked within the call. -/

noncomputable section
namespace Theseus.Logic.Guard
open Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

/-- The linear part of a pending cleanup is ownership of the saved
member. The caller keeps the permission for the borrowed integer. -/
def GuardRep (γ : GName) (l : Layout) (m : Memory) (n : Int) : Assertion := iprop(
  ⌜ObligationAt l m n⌝ ∗ point γ (addr l.copy) l.copyGeneration n)

abbrev guardOwn (γ : GName) := GuardRep γ localLayout

namespace GuardRep
variable {γ : GName} {l : Layout} {n : Int} {m : Memory}

theorem exclusive {l' : Layout} {n' : Int} {m' : Memory} (same : l.copy = l'.copy) :
    GuardRep γ l m n ∗ GuardRep γ l' m' n' ⊢ False := by
  unfold GuardRep
  rw [same]
  iintro ⟨⟨-,X⟩,-,Y⟩
  iapply Logic.exclusive $$ [$X $Y]

theorem invalidated {out : Memory} (dead : out.blocks[l.copy]? = some none) :
    world γ out ∗ GuardRep γ l m n ⊢ False := by
  unfold GuardRep
  iintro ⟨W,-,S⟩
  iapply stale (a := addr l.copy) dead $$ [$W $S]

/-- Transport the framed representation across a store to the borrow.
The permission to perform the store is handled separately by the callee. -/
theorem after_write (b : Block) (v : Int) :
    GuardRep γ l m n ⊢ GuardRep γ l (putInt m l.ref b v) n := by
  unfold GuardRep
  iintro ⟨%h,S⟩
  iframe
  ipureintro
  refine ⟨?_,h.stored.transport ?_ h.stored.runtime,h.valid,h.external,h.separate,h.exit⟩
  · simp [putInt, Ne.symm h.external, h.live]
  · simp [putInt, addr, Ne.symm h.separate]

end GuardRep

variable (c : Caller) (n a b : Int) (γ : GName)

theorem guard_after_bump :
    guardOwn γ (localMem c n a b n reserved) n ⊢
    guardOwn γ (localMem c n a b (n+1) reserved) n :=
  GuardRep.after_write (l := localLayout) (c.cell n) (n+1)

private theorem keep {m out : Memory} (h : Preserves m out Addr.null) :
    world γ m ⊢ world γ out := by
  unfold world
  iintro ⟨%σ,%ok,H⟩
  iexists σ
  iframe
  ipureintro
  intro j g z entry
  obtain ⟨d,hd,gen⟩ := ok _ _ _ entry
  exact ⟨d,h j d z (Ne.symm hd.nz) hd,gen⟩

theorem own_parameters :
    world γ (c.mem n) ⊢ |==> (world γ (entering c n a b).enter ∗
      point γ (addr 4) 0 a ∗ point γ (addr 5) 0 b) := by
  have ha : HasInt (firstParam c n a) (addr 4) (integer a) a :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hb : HasInt (entering c n a b).enter (addr 5) (integer b) b :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have allocA := fresh_point (γ := γ) ha rfl (frame_a c n a)
  have allocB := fresh_point (γ := γ) hb rfl (frame_b c n a b)
  rw [show (integer a).generation = 0 from rfl] at allocA
  rw [show (integer b).generation = 0 from rfl] at allocB
  iintro W
  imod allocA $$ W with ⟨W,A⟩
  imod allocB $$ W with ⟨W,B⟩
  imodintro
  iframe

theorem own_guard (token : Obligation (constructed c n a b) n) :
    world γ (entering c n a b).enter ⊢
    |==> (world γ (constructed c n a b) ∗ guardOwn γ (constructed c n a b) n) := by
  have alloc := fresh_point (γ := γ) token.stored rfl (frame_constructor c n a b)
  rw [show (localLayout.member n).generation = localLayout.copyGeneration from rfl] at alloc
  unfold guardOwn GuardRep
  iintro W
  imod alloc $$ W with ⟨W,S⟩
  imodintro
  iframe
  ipureintro
  exact token

theorem reserve_borrow :
    world γ (constructed c n a b) ∗ guardOwn γ (constructed c n a b) n ⊢
    world γ (localMem c n a b n reserved) ∗ guardOwn γ (localMem c n a b n reserved) n := by
  unfold guardOwn GuardRep
  iintro ⟨W,-,S⟩
  ihave W := keep γ (frame_reserve c n a b) $$ W
  iframe
  ipureintro
  exact borrower_preserves ..

/-- The bump update owns only x. The saved field and lexical action
are retained while the external cell changes. -/
theorem update_borrow :
    world γ (localMem c n a b n reserved) ∗ point γ x c.generation n ∗
      guardOwn γ (localMem c n a b n reserved) n ⊢
    |==> (world γ (localMem c n a b (n+1) reserved) ∗ point γ x c.generation (n+1) ∗
      guardOwn γ (localMem c n a b (n+1) reserved) n) := by
  have h : HasInt (localMem c n a b n reserved) x (c.cell n) n :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have write := write_point (γ := γ) h (n+1)
  rw [show (c.cell n).generation = c.generation from rfl,
      show putInt (localMem c n a b n reserved) x (c.cell n) (n+1) =
        localMem c n a b (n+1) reserved from rfl] at write
  iintro ⟨W,X,G⟩
  imod write $$ [$W $X] with ⟨W,X⟩
  ihave G := guard_after_bump c n a b γ $$ G
  imodintro
  iframe

variable (u : Bool)

theorem begin_cleanup :
    world γ (localMem c n a b (n+1) reserved) ∗ guardOwn γ (localMem c n a b (n+1) reserved) n ⊢
    world γ (owed c n a b (n+1) u) ∗ guardOwn γ (owed c n a b (n+1) u) n := by
  unfold guardOwn GuardRep
  iintro ⟨W,-,S⟩
  ihave W := keep γ (frame_release c n a b u) $$ W
  iframe
  ipureintro
  exact (dtor_ready ..).1

/-- Write back the saved value, then invalidate the saved member as its
owner releases storage. A pending exception stays live throughout. -/
theorem consume_guard (v : Int) :
    world γ (owed c n a b v u) ∗ point γ x c.generation v ∗ guardOwn γ (owed c n a b v u) n ⊢
    |==> (world γ (destroyed c n a b v u) ∗ point γ x c.generation n) := by
  have h : HasInt (owed c n a b v u) x (c.cell v) v := by
    cases u <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have write := write_point (γ := γ) h n
  rw [show (c.cell v).generation = c.generation from rfl] at write
  have retire := end_point (γ := γ) (a := addr localLayout.copy)
    (g := localLayout.copyGeneration) (n := n) (restored c n a b v u).2.2
    (frame_destructor c n a b v u)
  unfold guardOwn GuardRep
  iintro ⟨W,X,-,S⟩
  imod write $$ [$W $X] with ⟨W,X⟩
  imod retire $$ [$W $S] with W
  imodintro
  iframe

theorem drop_parameters :
    world γ (destroyed c n a b (n+1) u) ∗ point γ (addr 4) 0 a ∗ point γ (addr 5) 0 b ⊢
    |==> world γ (callerOut c n u) := by
  have dropB := end_point (γ := γ) (g := 0) (n := b)
    (by cases u <;> rfl) (frame_drop_b c n a b u)
  have dropA := end_point (γ := γ) (g := 0) (n := a)
    (by cases u <;> rfl) (frame_drop_a c n a b u)
  iintro ⟨W,A,B⟩
  imod dropB $$ [$W $B] with W
  imod dropA $$ [$W $A] with W
  imodintro
  iframe

theorem update_attempt (R : Assertion) :
    world γ (c.mem n) ∗ point γ x c.generation n ∗ R ⊢
    |==> (world γ (if a < b then thrown c n else normal c n) ∗ point γ x c.generation n ∗ R) := by
  have drop := drop_parameters c n a b γ (decide (a < b))
  simp only [callerOut, decide_eq_true_eq] at drop
  iintro ⟨W,X,H⟩
  imod own_parameters c n a b γ $$ W with ⟨W,A,B⟩
  imod own_guard c n a b γ (ctor_owns ..) $$ W with ⟨W,G⟩
  ihave ⟨W,G⟩ := reserve_borrow c n a b γ $$ [$W $G]
  imod update_borrow c n a b γ $$ [$W $X $G] with ⟨W,X,G⟩
  ihave ⟨W,G⟩ := begin_cleanup c n a b γ (decide (a < b)) $$ [$W $G]
  imod consume_guard c n a b γ (decide (a < b)) (n+1) $$ [$W $X $G] with ⟨W,X⟩
  imod drop $$ [$W $A $B] with W
  imodintro
  iframe

end Theseus.Logic.Guard

noncomputable section
namespace Theseus.Logic.Guard
open Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

/-- The saved permission cannot outlive its enclosing object. -/
theorem guard_invalidated (c : Caller) (n a b v : Int) (u : Bool) (γ : GName) :
    world γ (destroyed c n a b v u) ∗ guardOwn γ (owed c n a b v u) n ⊢ False := by
  exact GuardRep.invalidated (l := localLayout) (restored c n a b v u).2.2

end Theseus.Logic.Guard
