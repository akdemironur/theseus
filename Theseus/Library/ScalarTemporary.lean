import Theseus.Library.Reverse.ClientArray
import Theseus.Logic.ArrayOwnership
import Theseus.Logic.Changes

/-! Materializing an int literal in a full expression. An intervening
call may change arbitrary earlier cells and use further retired slots.
The temporary is removed exactly when its own scope expires. -/
noncomputable section
namespace Theseus.Library.ScalarTemporary
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def expr (pos : String) (z : Int) : Expr :=
  .cast ⟨.int,.xvalue,pos⟩ "MaterializeTemporaryExpr" (.lit ⟨.int,.prvalue,pos⟩ z)

def addr (m : Memory) : Addr := ⟨m.blocks.size,0⟩

def block (z : Int) : Block :=
  {storage := .auto,size := 1,ty := some .int,fill := .uninit,cells := Std.TreeMap.ofList [(0,Value.num z)]}

def active (m : Memory) (z : Int) : Memory :=
  ⟨m.blocks.push (some (block z)),{owned := [m.blocks.size]} :: m.scopes⟩

def clear (m out : Memory) : Memory :=
  ⟨out.blocks.setIfInBounds m.blocks.size none,m.scopes⟩

variable {p : Program} {m out : Memory} {z : Int} {γ : GName} {k : Code} {vs : Stack}
  {cost : Nat} {W : Nat → Prop}

theorem old (z : Int) (j : Nat) (lt : j < m.blocks.size) :
    (active m z).blocks[j]? = m.blocks[j]? := by
  simp only [active,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]

theorem present : (active m z).blocks[m.blocks.size]? = some (some (block z)) := by
  simp [active]

theorem eval (pos : String) (fit : Fits z) (room : m.blocks.size < 2^31) :
    Eval p (expr pos z) m.enter (.loc (addr m)) (active m z) := by
  let i : Info := ⟨.int,.xvalue,pos⟩
  let e := Expr.lit ⟨.int,.prvalue,pos⟩ z
  have material : m.enter.materialize .int (.num z) = .ok (active m z,.loc (addr m)) := by
    have small : ¬2147483648 ≤ m.blocks.size := Nat.not_le_of_lt room
    simp [Memory.materialize,Memory.reserve,Memory.enter,small,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  intro k vs
  refine To.step (u := .live (.eval e :: .cast i "MaterializeTemporaryExpr" :: k)
    vs m.enter) rfl rfl ?_
  refine (Eval.lit _ _).trans (Segment.one ?_ rfl)
  rw [Automatic.Site.literal_int pos fit]
  change [applyCast i "MaterializeTemporaryExpr" k (.num z :: vs) m.enter] = _
  simp [applyCast,pop,i,checked,material,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem issue (z : Int) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    heap γ m ⊢ |==> (heap γ (active m z) ∗ owner γ m.blocks.size .auto .int 1 ∗
      integer γ (addr m) 0 z) := by
  have alloc : Allocation (active m z) m.blocks.size (block z) .auto .int [z].length :=
    ⟨nz,present,rfl,rfl,rfl⟩
  have get : ∀ i x, [z][i]? = some x →
      Slot (active m z) ⟨m.blocks.size,i⟩ (block z) 0 .int .live (.num x) := by
    rintro (_|i) x hx
    · simp at hx
      subst x
      exact ⟨nz,present,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    · simp at hx
  have add := fresh_array (γ := γ) (m := m) (by simp) alloc get
    (fun j _ hj => (old z j (Array.getElem?_eq_some_iff.mp hj).choose).trans hj) rt
  simp only [slice,List.length_cons,List.length_nil,addr] at add ⊢
  iintro W
  imod add $$ W with ⟨W,O,I,-⟩
  imodintro
  iframe

theorem preserved (step : Changes (active m z) out cost W) :
    ∃ cells, out.blocks[m.blocks.size]? = some (some {block z with cells}) :=
  step.shape _ _ present

theorem prior (j : Nat) (ne : j ≠ m.blocks.size) :
    (clear m out).blocks[j]? = out.blocks[j]? := by
  simp [clear,Ne.symm ne]

theorem retired (step : Changes (active m z) out cost W) :
    (clear m out).blocks[m.blocks.size]? = some none := by
  obtain ⟨_,atTemp⟩ := preserved step
  have lt := (Array.getElem?_eq_some_iff.mp atTemp).choose
  simp [clear,lt]

theorem leave (step : Changes (active m z) out cost W) :
    To p (.live (.leave :: k) vs out) (.live k vs (clear m out)) := by
  obtain ⟨_,atTemp⟩ := preserved step
  have lt := (Array.getElem?_eq_some_iff.mp atTemp).choose
  have retire : Memory.retire out.blocks.size out.blocks m.blocks.size =
      out.blocks.setIfInBounds m.blocks.size none := by
    cases sz : out.blocks.size with
    | zero => omega
    | succ t => rw [Memory.retire,atTemp]; rfl
  have leave : out.leave = clear m out := by
    simp [Memory.leave,step.scopes,active,atTemp,Memory.expire,retire,block,clear]
  have actions : out.actions = [] := by
    simp [Memory.actions,step.scopes,active,block,Memory.interleaveExits]
  rw [← leave]
  exact To.leave actions

theorem retire (step : Changes (active m z) out cost W) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) :
    heap γ out ∗ owner γ m.blocks.size .auto .int 1 ∗ integer γ (addr m) 0 z ⊢
      |==> heap γ (clear m out) := by
  obtain ⟨cells,atTemp⟩ := preserved step
  have alloc : Allocation out m.blocks.size {block z with cells} .auto .int [z].length :=
    ⟨nz,atTemp,rfl,rfl,rfl⟩
  have release := retire_array (γ := γ) (xs := [z]) (g := 0) alloc (retired step) prior rt
  iintro ⟨W,O,I⟩
  iapply release
  simp only [slice,List.length_cons,List.length_nil,addr] at *
  iframe

theorem changed (step : Changes (active m z) out cost W) :
    Changes m (clear m out) (1+cost) W := by
  have size : out.blocks.size = m.blocks.size+1+cost := by simpa [active] using step.size
  refine ⟨rfl,by simp [clear,size,Nat.add_assoc],?_,?_,?_,?_⟩
  · intro j lo hi
    by_cases eq : j = m.blocks.size
    · subst j; exact retired step
    rw [prior _ eq]
    apply step.retired
    · simp only [active,Array.size_push]; omega
    · simpa [clear] using hi
  · intro j hj
    have lt := (Array.getElem?_eq_some_iff.mp hj).choose
    rw [prior _ (Nat.ne_of_lt lt)]
    exact step.dead _ ((old z _ lt).trans hj)
  · intro j b hb
    have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    rw [prior _ (Nat.ne_of_lt lt)]
    exact step.shape _ _ ((old z _ lt).trans hb)
  · intro j lt away
    rw [prior _ (Nat.ne_of_lt lt),step.same _ (by simp [active]; omega) away,old z _ lt]

end Theseus.Library.ScalarTemporary
