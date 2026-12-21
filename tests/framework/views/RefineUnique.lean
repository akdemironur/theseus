import Theseus.Framework.Refinement
import Theseus.Library.Unique.Implementation
import Theseus.Library.Unique.Links

/-! The loan retains a closure for exactly one dynamic int. The two
assignment branches differ in their inputs, outputs and physical cost.
The source permissions establish separation for the two-object branch. -/
noncomputable section
namespace Theseus.Tests.RefineUnique
open Framework.Refinement Library Library.Unique Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {V : Unique.View} {s d : Site} {x y : Int} {j : Nat}
  {m out : Memory} {p : Program} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} {h r : Holding}

/-- The key for disposal stays in the closure. Neither the borrower nor
the observer gets an extra owner of the allocation. -/
def payload (V : Unique.View) (γ : GName) (s : Site) (j : Nat) : Loan Int where
  full x := V.own γ s (some (j,x))
  part x := iprop(V.hold γ s (some j) ∗ integer γ ⟨j,0⟩ 0 x)
  expose := by
    intro x
    iintro F
    ihave ⟨H,X,K⟩ := V.borrow γ s j x $$ F
    isplitl [H X]
    · iframe
    iintro %y ⟨G,Y⟩
    iapply K $$ %y G Y

theorem writeBack {b : Block} (slot : Slot m ⟨j,0⟩ b 0 .int .live (.num x)) :
    heap γ m ∗ V.own γ s (some (j,x)) ⊢
      |==> (heap γ (put m ⟨j,0⟩ b (.num y)) ∗ V.own γ s (some (j,y))) := by
  apply (payload V γ s j).update (x := x) (y := y)
  dsimp only [payload]
  iintro ⟨W,H,X⟩
  imod Indexed.write (w := .num y) slot True.intro $$ [$W $X] with ⟨W,Y⟩
  imodintro
  iframe

/-- Retaining the lent cell after closing duplicates the cell ticket,
even if the claimed returned value is different. -/
theorem unclosed :
    (payload V γ s j).full x ∗ integer γ ⟨j,0⟩ 0 y ⊢ False := by
  dsimp only [payload,Unique.View.own,asset]
  iintro ⟨⟨-, -,X⟩,Y⟩
  iapply Indexed.exclusive $$ [$X $Y]

def GetClosed (p : Program) (V : Unique.View) : Prop :=
  ∀ γ m s j x k vs, Object.Ordinary k → V.valid m s (some (j,x)) →
    m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p getName [.ptr s.loc] m (V.own γ s (some (j,x))) k vs
      (fun e out w => iprop(⌜e = .value (ptr (some j)) ∧ w = [] ∧
        V.valid out s (some (j,x)) ∧ Unique.Post m out 1 (fun _ => False) none⌝ ∗
        V.own γ s (some (j,x))))

theorem getClosed (get : Get p V) : GetClosed p V := by
  intro γ m s j x k vs ordinary valid room i order stack hd
  apply (payload V γ s j).use (x := x) (y := x)
  have raw := get γ m s (some j) k vs ordinary valid.1 valid.2 room i order stack hd
  refine (raw.frame (integer γ ⟨j,0⟩ 0 x)).consequence .rfl ?_
  intro e out w
  dsimp only [Unique.observed,payload]
  iintro ⟨⟨%facts,H⟩,X⟩
  obtain ⟨ret,word,live,target,change⟩ := facts
  iframe H X
  ipureintro
  exact ⟨ret,word,⟨live,target⟩,change⟩

def handleModel (V : Unique.View) (s : Site) : Model Holding :=
  ⟨fun m h => V.valid m s h, fun γ h => V.own γ s h⟩

def self (V : Unique.View) (s : Site) : Operation Holding Holding where
  input := handleModel V s
  output := handleModel V s
  relates h r := r = h
  reply _ _ := .value (.loc s.loc)
  word _ _ := []
  charge _ := 1
  phases _ _ := [⟨s.root,some .live,some .live⟩]
  effect _ _ m out := Unique.Post m out 1 (fun _ => False) none

theorem checkSelf (spec : SelfAssign p V) (ordinary : Object.Ordinary k)
    (valid : V.valid m s h) (room : m.blocks.size + 1 ≤ 2^31)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs)) :
    (self V s).Checked γ p (.live (.invoke i assignName order :: k) stack m) m h k vs := by
  refine Operation.check (y := h) valid
    (spec γ m s h k vs ordinary valid room i order stack hd) ?_
  rintro e out w ⟨ret,word,after,change⟩
  refine ⟨rfl,ret,word,change.size,after,?_,change⟩
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨V.active valid.1,V.active after.1⟩

theorem selfRule (spec : SelfAssign p V) : SelfAssign p V := by
  intro γ m s h k vs ordinary valid room i order stack hd
  have checked := checkSelf (γ := γ) (i := i) spec ordinary valid room hd
  apply checked.escape
  intro r e out w f
  have eq : r = h := f.accepted
  subst r
  dsimp only [self,handleModel,unchanged]
  iintro H
  iframe H
  ipureintro
  exact ⟨f.result,f.events,f.valid,f.physical⟩

def owners (V : Unique.View) (s d : Site) : Model (Holding × Holding) :=
  ⟨fun m x => V.valid m s x.1 ∧ V.valid m d x.2,
   fun γ x => iprop(V.own γ s x.1 ∗ V.own γ d x.2)⟩

def expired : Point → List Framework.Refinement.Transition
  | none => []
  | some j => [⟨j,some .live,none⟩]

def moves (x y : Holding × Holding) := y.1 = x.2 ∧ y.2 = none

def transfer (V : Unique.View) (s d : Site) : Operation (Holding × Holding) (Holding × Holding) where
  input := owners V s d
  output := owners V s d
  relates := moves
  reply _ _ := .value (.loc s.loc)
  word _ _ := []
  charge _ := 5
  phases x _ := expired (targetOf x.1)
  effect x _ m out := s.root ≠ d.root ∧ Apart x.1 x.2 ∧
    Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf x.1)

def movePlan : Operation.Synthesis moves where
  choose x := (x.2,none)
  sound _ := ⟨rfl,rfl⟩
  unique := by
    intro x y z left right
    exact Prod.ext (left.1.trans right.1.symm) (left.2.trans right.2.symm)

/-- The two-object branch learns distinctness from the spatial
resources. The raw pointer arguments alone give no such fact. -/
theorem separation :
    heap γ m ∗ (V.own γ s h ∗ V.own γ d r) ⊢ ⌜s.root ≠ d.root ∧ Apart h r⌝ := by
  unfold Unique.View.own
  iintro ⟨-,⟨F,X⟩,G,Y⟩
  ihave %different := V.distinct $$ [$F $G]
  ihave %apart := asset.apart $$ [$X $Y]
  ipureintro
  exact ⟨different,apart⟩

private theorem retirement {q : Point} {W : Nat → Prop} (target : Target m q)
    (change : Unique.Post m out 5 W q) : ∀ t ∈ expired q, t.Holds m out := by
  cases q with
  | none => simp [expired]
  | some j =>
    intro t mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨b,alloc,plain⟩ := target
    exact ⟨⟨b,alloc.present,plain.live⟩,change.freed j rfl⟩

theorem checkTransfer (spec : Assign p V) (ordinary : Object.Ordinary k)
    (dst : V.valid m s h) (src : V.valid m d r) (room : m.blocks.size + 5 ≤ 2^31)
    (hd : gather order stack = ([.ptr s.loc,.loc d.loc],vs)) :
    (transfer V s d).Checked γ p (.live (.invoke i assignName order :: k) stack m)
      m (h,r) k vs := by
  refine ⟨⟨dst,src⟩, Rule.inspect (separation (V := V) (h := h) (r := r) (s := s) (d := d)) ?_⟩
  rintro ⟨different,apart⟩
  have raw := spec γ m s d h r k vs ordinary dst src room i order stack hd
  refine (Operation.check (op := transfer V s d) (x := (h,r)) (y := (r,none))
    ⟨dst,src⟩ raw ?_).rule
  rintro e out w ⟨ret,word,dst',src',change⟩
  exact ⟨movePlan.sound (h,r),ret,word,change.size,⟨dst',src'⟩,
    retirement dst.2 change,⟨different,apart,change⟩⟩

theorem transferRule (spec : Assign p V) : Assign p V := by
  intro γ m s d h r k vs ordinary dst src room i order stack hd
  have checked := checkTransfer (γ := γ) (i := i) spec ordinary dst src room hd
  refine (checked.synthesize movePlan).consequence .rfl ?_
  intro e out w
  dsimp only [Operation.result,transfer,owners,movePlan,movedTo]
  iintro ⟨%f,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨f.result,f.events,f.valid.1,f.valid.2,f.physical.2.2⟩
  · iexact H

theorem invalidated {e : Exit} {w : Word}
    (f : (transfer V s d).Facts (h,r) (r,none) m e out w)
    (old : targetOf h = some j) :
    heap γ out ∗ asset γ (some (j,x)) ⊢ False := by
  have gone : Framework.Refinement.Transition.Holds ⟨j,some .live,none⟩ m out := by
    apply f.transitions
    simp [transfer,old,expired]
  exact asset.stale gone.2

/-- A previous holder cannot retain a live handle to the disposed
allocation. -/
theorem oldHandle {e : Exit} {w : Word}
    (f : (transfer V s d).Facts (h,r) (r,none) m e out w)
    (old : targetOf h = some j) :
    heap γ out ∗ V.own γ s (some (j,x)) ⊢ False := by
  unfold Unique.View.own
  iintro ⟨W,-,A⟩
  iapply invalidated (x := x) f old $$ [$W $A]

theorem noSecondOwner :
    V.own γ s (some (j,x)) ∗ V.own γ d (some (j,y)) ⊢ False := by
  unfold Unique.View.own
  iintro ⟨⟨-,X⟩,-,Y⟩
  iapply asset.exclusive $$ [$X $Y]

theorem linked (link : Header.Linked library p) :
    GetClosed p concrete ∧ SelfAssign p concrete ∧ Assign p concrete := by
  have spec := implementation link
  exact ⟨getClosed spec.get,selfRule spec.self,transferRule spec.assign⟩

example : GetClosed programA concrete := (linked linkA).1
example : SelfAssign programA concrete := (linked linkA).2.1
example : Assign programB concrete := (linked linkB).2.2
end Theseus.Tests.RefineUnique
