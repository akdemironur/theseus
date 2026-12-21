import Theseus.Logic.IndexedRules
import Theseus.Logic.Changes

/-! A nested statement starts at the caller's exact slot count. Its
scope must give back every old block, retain all holes, consume every
new resource and account for its complete ordered word. -/
noncomputable section
namespace Theseus.Framework.Invoke
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def restored (m : Memory) (cost : Nat) (w : Word) : Ensures :=
  fun e out ev => iprop(⌜e = .fall ∧ ev = w ∧ Changes m out cost (fun _ => False)⌝)

def Scoped (p : Program) (s : Stmt) (base cost : Nat) (w : Word) : Prop :=
  ∀ γ m k vs, m.blocks.size = base → m.blocks[0]? = some none → m.constantFloor = none →
    Object.Ordinary k → base + cost ≤ 2^31 →
    Rule γ p (.live (.exec s :: k) vs m) m iprop(emp) k vs (restored m cost w)

def paused (ss : List Stmt) (k : Code) := ss.map Instr.exec ++ k

theorem ordinary {k : Code} (ok : Object.Ordinary k) (ss : List Stmt) :
    Object.Ordinary (paused ss k) := by
  induction ss with
  | nil => exact ok
  | cons _ _ ih => exact ih

theorem Scoped.resume {p : Program} {s : Stmt} {base cost : Nat} {w prior : Word}
    {m : Memory} {k : Code} {vs : Stack} {γ : GName} {R : Assertion} {post : Logic.Post}
    (run : Scoped p s base cost w)
    (size : m.blocks.size = base) (zero : m.blocks[0]? = some none) (rt : m.constantFloor = none)
    (normal : Object.Ordinary k) (room : base + cost ≤ 2^31)
    (next : ∀ out, Changes m out cost (fun _ => False) →
      iprop(heap γ out ∗ R ⊢ wp p (.live k vs out) (prior ++ w) post)) :
    heap γ m ∗ R ⊢ wp p (.live (.exec s :: k) vs m) prior post := by
  have inside := run γ m k vs size zero rt normal room
  refine BIBase.Entails.trans ?_ ((inside.frame R).use ?_)
  · iintro ⟨H,X⟩
    iframe
  intro e out ev
  unfold restored
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,kept⟩ := facts
  simp only [Logic.resume]
  iapply next out kept $$ [$H $X]

end Theseus.Framework.Invoke
