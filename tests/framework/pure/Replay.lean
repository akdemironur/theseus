import Theseus.Framework.Pure

/-! Literal, producer-independent replay. The denotations are translated
back to local propositions before entering any C++ proof. The two final
integer bridges have no source assumptions other than the certified facts. -/
namespace Theseus.Tests.PureSites.Trace
open Framework.Pure Framework.Integral Logic

def queueFacts : List Affine :=
  [⟨-1,0,1,-1⟩, ⟨0,-1,1,0⟩, ⟨0,0,-1,1073741824⟩]

def signedSum : Affine := ⟨-1,-1,0,2147483647⟩
def singleTurn : Affine := ⟨-1,-1,2,-1⟩

def signedProof : Linear := .add (.add (.cite 0) (.cite 1)) (.mul 2 (.cite 2))

/-- Split at the one-turn boundary. The forbidden branch sums to -1,
so it cannot be used to supply an unproved result. -/
def turnProof : Linear :=
  .branch singleTurn (.cite 0)
    (.close singleTurn (.add (.cite 0) (.add (.cite 1) (.cite 2))))

theorem queueDenote {n h i : Nat}
    (safe : Affine.Holds ⟨h,i,n⟩ signedSum)
    (once : Affine.Holds ⟨h,i,n⟩ singleTurn) :
    h+i ≤ 2147483647 ∧ h+i < 2*n := by
  simp [Affine.Holds, Affine.eval, signedSum, singleTurn] at *
  omega

theorem queueBound {n h i : Nat} (head : h < n) (count : i ≤ n)
    (limit : n ≤ 1073741824) : h+i ≤ 2147483647 ∧ h+i < 2*n := by
  have ctx : Valid ⟨h,i,n⟩ queueFacts := by
    simp [Valid, queueFacts, Affine.Holds, Affine.eval]
    omega
  exact queueDenote (Linear.replay (t := signedProof) ctx (by decide))
    (Linear.replay (t := turnProof) ctx (by decide))

def offsetFacts : List Affine :=
  [⟨1,-1,0,2147483648⟩, ⟨-1,1,0,2147483647⟩]

def stepMin : Affine := ⟨1,-1,0,9223372036854775809⟩
def stepMax : Affine := ⟨-1,1,0,9223372036854775806⟩
def minProof : Linear := .add (.cite 0) (.slack 9223372034707292161)
def maxProof : Linear := .add (.cite 1) (.slack 9223372034707292159)

theorem stepDenote {n x : Int}
    (lo : Affine.Holds ⟨n,x,0⟩ stepMin) (hi : Affine.Holds ⟨n,x,0⟩ stepMax) :
    Width.i64.Safe (n-x+1) := by
  simp [Affine.Holds, Affine.eval, stepMin, stepMax, Width.Safe] at *
  omega

theorem stepSafe {n x : Int} (fits : Fits (n-x)) : Width.i64.Safe (n-x+1) := by
  have ctx : Valid ⟨n,x,0⟩ offsetFacts := by
    simp [Valid, offsetFacts, Affine.Holds, Affine.eval, Fits] at *
    omega
  exact stepDenote (Linear.replay (t := minProof) ctx (by decide))
    (Linear.replay (t := maxProof) ctx (by decide))

def plusOne : Term := .plus .x (.lit 1)
def incrementSum : Term := .plus (.wrap .w32 .x) (.lit 1)
def incrementLeft : Term := .wrap .w32 incrementSum
def regular : Modular :=
  .chain (.reduce .w32 incrementSum) (.add (.reduce .w32 .x) (.same (.lit 1)))

def atMax : List Edge := [(plusOne, .lit 2147483648)]
def wrap : Modular :=
  .chain regular (.chain (.rewrite 0) (.literal 2147483648 (-2147483648)))

theorem next {x : Int} (fits : Fits x) :
    Width.i32.image (Width.u32.result (Width.u32.image x + 1)) =
      (if x = 2147483647 then -2147483648 else x+1) := by
  split
  · rename_i atEnd
    have ctx : Equalities ⟨x,0,0⟩ atMax := by
      subst x
      simp [Equalities, atMax, plusOne, Term.eval]
    exact Width.i32.prove (by simp only [Width.Representable, Fits]; decide) (Modular.replay (w := .w32) (t := wrap)
      (goal := (incrementLeft, .lit (-2147483648))) ctx (by decide))
  · have ctx : Equalities ⟨x,0,0⟩ [] := by simp [Equalities]
    exact Width.i32.prove (by simp only [Width.Representable, Fits] at *; omega)
      (Modular.replay (w := .w32) (t := regular) (goal := (incrementLeft, plusOne)) ctx
        (by decide))

def difference : Term := .minus (.wrap .w64 .x) (.wrap .w64 .y)
def offsetEdge : Edge := (.wrap .w64 difference, .minus .x .y)
def subtract : Modular :=
  .chain (.reduce .w64 difference) (.sub (.reduce .w64 .x) (.reduce .w64 .y))

theorem offset {n x : Int} (fits : Fits (n-x)) :
    Width.i32.image (Width.u64.result (Width.u64.image n - Width.u64.image x)) = n-x :=
  Width.i32.prove fits (Modular.replay (w := .w32) (v := ⟨n,x,0⟩) (Γ := [])
    (t := subtract) (goal := offsetEdge) (by simp [Equalities]) (by decide))

end Theseus.Tests.PureSites.Trace
