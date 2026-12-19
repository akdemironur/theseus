import Theseus.Framework.MethodBody
import Theseus.Library.Dynamic.Delete
import Theseus.Logic.Changes

/-! Physical deletion of a nullable base pointer to a plain allocation.
Allocation validity determines which machine step is allowed. Iris
ownership remains a separate requirement for changing the world. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method Library.Dynamic

def baseAddress : Option Nat → Addr
  | none => .null
  | some j => ⟨j,0⟩

def dropped (m : Memory) : Option Nat → Memory
  | none => m
  | some j => released m j

def Disposable (m : Memory) (array : Bool) (t : Ty) (n : Nat) (q : Option Nat) : Prop :=
  ∀ j, q = some j → ∃ b, Allocation m j b (.dynamic array) t n ∧ Plain b

variable {m out : Memory} {array : Bool} {t : Ty} {n j : Nat} {q : Option Nat}
  {cls : String} {a : Addr} {p : Program} {arg : Arg} {i : Info} {e : Expr}

theorem dropped_size (m : Memory) (q : Option Nat) :
    (dropped m q).blocks.size = m.blocks.size := by
  cases q
  · rfl
  · exact released_size _ _

theorem dropped_scopes (m : Memory) (q : Option Nat) :
    (dropped m q).scopes = m.scopes := by cases q <;> rfl

theorem dropped_runtime (rt : m.constantFloor = none) (q : Option Nat) :
    (dropped m q).constantFloor = none := by cases q <;> exact rt

theorem dropped_other (m : Memory) (diff : q ≠ some j) :
    (dropped m q).blocks[j]? = m.blocks[j]? := by
  cases q
  · rfl
  · exact released_other _ (fun eq => diff (congrArg some eq.symm))

namespace Disposable

theorem transport (ok : Disposable m array t n q)
    (same : ∀ j, q = some j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Disposable out array t n q := by
  intro j eq
  obtain ⟨b,a,plain⟩ := ok j eq
  have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
  exact ⟨b,{a with present := (same j eq lt).trans a.present},plain⟩

theorem expired (ok : Disposable m array t n q) (eq : q = some j) :
    (dropped m q).blocks[j]? = some none := by
  obtain ⟨_,a,_⟩ := ok j eq
  rw [eq]
  exact released_at a.present

theorem commute (ok : Disposable m array t n q) :
    dropped (body cls a arg m) q = body cls a arg (dropped m q) := by
  cases q with
  | none => rfl
  | some j =>
    obtain ⟨_,grant,_⟩ := ok j rfl
    have lt := (Array.getElem?_eq_some_iff.mp grant.present).choose
    have lt' : j < m.blocks.size + 1 := by omega
    have lt'' : j < m.blocks.size + 1 + 1 := by omega
    cases arg <;> simp [dropped,released,body,frame,Arg.attach,Memory.enter,
      Array.setIfInBounds,Array.set_push,lt,lt',lt'']

theorem eval (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e m (.ptr (baseAddress q)) m) :
    Eval p (.deleteObj i array e) m .unit (dropped m q) := by
  cases q with
  | none => exact delete_null read
  | some j =>
    obtain ⟨_,alloc,plain⟩ := ok j rfl
    intro k vs
    exact To.step rfl rfl ((read _ _).trans (free_typed alloc plain one))

theorem discard (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e (body cls a arg m) (.ptr (baseAddress q)) (body cls a arg m)) :
    Exec p (.eval (.deleteObj i array e)) (body cls a arg m) (body cls a arg (dropped m q)) := by
  rw [← ok.commute]
  exact Exec.discard ((ok.transport (fun _ _ lt => Library.Method.prior lt)).eval one read)

end Disposable

theorem MethodBody.delete {d : Definition p} {ss : List Stmt} {cost : Nat} {v : Value}
    (ok : Disposable m array t n q) (one : array = false → n = 1)
    (read : Eval p e (body cls a arg m) (.ptr (baseAddress q)) (body cls a arg m))
    (tail : MethodBody d cls a arg .none ss (dropped m q) out v cost) :
    MethodBody d cls a arg .none (.eval (.deleteObj i array e) :: ss) m out v cost :=
  MethodBody.step (next := .none) (ok.discard one read) tail

end Theseus.Framework
