import Spec
import Theseus.Framework.Counterexample

namespace App
open Theseus Framework.Counterexample

-- Mutant: dst[n+1] = src[n]. Both requested one-cell views contain 9.
-- The extra cell belongs to the caller, so changing it alone refutes the frame.
def src : Addr := ⟨1,0⟩
def dst : Addr := ⟨2,0⟩
def destBlock : Block :=
  { storage := .auto, ty := some .int, size := 2, fill := .num (-1)
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 9) }

def before : Memory :=
  { blocks := #[none,some { storage := .auto, ty := some .int, size := 1,
                             fill := .num 9, cells := ∅ },some destBlock]
    scopes := [{owned := [1,2]}] }

def actual : Stack := (arguments src dst 1).reverse
def site : Info := ⟨.void, .prvalue, "copy"⟩
def entry : State := .live [.invoke site symbol [0,1,2]] actual before

theorem valid : callReady before src dst [9] [9] false [0,1,2] actual [] := by
  refine ⟨rfl,⟨by decide,_,rfl,rfl,rfl,by decide,?_⟩,
    ⟨by decide,_,rfl,rfl,rfl,by decide,?_⟩,Or.inl (by decide),by decide,rfl⟩
  all_goals
    intro j x h
    cases j with
    | zero => cases h; exact ⟨rfl,rfl⟩
    | succ => contradiction

def changed (vs : Stack) (out : Memory) : Bool :=
  match vs, out.blocks[dst.block]? with
  | [.unit], some (some b) => match b.cells[1]? with
    | some (Value.num 9) => true
    | _ => false
  | _,_ => false

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem trace : ∃ vs out, Reaches program .all entry (.live [] vs out) ∧ changed vs out = true :=
  witness 256 (by decide +kernel)

theorem violation : ¬ Claim program := by
  intro promise
  obtain ⟨out,⟨_,_,_,frame⟩,run⟩ := promise.2.2 _ _ _ _ _ _ site [] _ _ _
    (by unfold allowed; decide) valid
  obtain ⟨vs,observed,path,bad⟩ := trace
  obtain ⟨rfl,rfl⟩ := agrees path run
  obtain ⟨cells,atDst,rest⟩ := frame.2.2.2.2 destBlock rfl
  have unchanged : cells[1]? = none := (rest 1 (Or.inr (by decide))).trans rfl
  simp [changed,atDst,unchanged] at bad

end App
