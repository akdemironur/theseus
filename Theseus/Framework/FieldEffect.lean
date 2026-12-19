import Theseus.Framework.FieldMode
import Theseus.Framework.Method
import Theseus.Framework.SpatialMode
import Theseus.Logic.Invocation

/-! Lift a direct method effect to Iris under a separating frame. The
client can choose the operand schedule and the physical caller stack. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method Iris Iris.BI
local bi (IProp CppGF)

def OrdinaryEffect (p : Program) (name : String) (a : Addr) (args : Stack)
    (m out : Memory) (v : Value) (n : Nat) :=
  ∀ {i order stack k vs}, gather order stack = (.ptr a :: args,vs) →
    Object.Ordinary k → m.blocks.size + n ≤ 2^31 →
    To p (.live (.invoke i name order :: k) stack m)
      (.live k (v :: vs) (padded out n))

variable {p : Program} {name : String} {a : Addr} {args : Stack} {m out : Memory}
  {v : Value} {n : Nat} {γ : GName} {P R S F : Assertion} {k : Code} {vs : Stack}
  {Q : Ensures}

theorem FieldEffect.ordinary (step : FieldEffect p name a args m out v n) :
    OrdinaryEffect p name a args m out v n :=
  fun hd phase => step hd (phase _ _)


theorem framedUpdate {s : State} {exit : Exit} {word : Word}
    (path : Segment p s (resume k vs exit out) word)
    (update : heap γ m ∗ S ⊢ |==> (heap γ out ∗ R))
    (take : Take P S F) (finish : R ∗ F ⊢ Q exit out word) : Rule γ p s m P k vs Q := by
  refine Rule.lift path ?_
  iintro ⟨W,H⟩
  unfold Take at take
  ihave ⟨X,T⟩ := take $$ H
  imod update $$ [$W $X] with ⟨W,Y⟩
  imodintro
  iframe W
  iapply finish $$ [$Y $T]

namespace OrdinaryEffect

theorem inspect {φ : Prop} (read : heap γ m ∗ P ⊢ ⌜φ⌝)
    (next : φ → Invocation γ p name args m P k vs Q) :
    Invocation γ p name args m P k vs Q :=
  fun i order stack hd => Rule.inspect read (fun fact => next fact i order stack hd)

theorem changed (step : OrdinaryEffect p name a args m out v n)
    (ordinary : Object.Ordinary k) (space : m.blocks.size + n ≤ 2^31)
    (update : heap γ m ∗ S ⊢ |==> (heap γ (padded out n) ∗ R))
    (take : Take P S F) (finish : R ∗ F ⊢ Q (.value v) (padded out n) []) :
    Invocation γ p name (.ptr a :: args) m P k vs Q := by
  intro i order stack hd
  exact framedUpdate (exit := .value v) (out := padded out n)
    (step hd ordinary space) update take finish

theorem unchanged (step : OrdinaryEffect p name a args m m v n)
    (ordinary : Object.Ordinary k) (space : m.blocks.size + n ≤ 2^31)
    (runtime : m.constantFloor = none)
    (finish : P ⊢ Q (.value v) (padded m n) []) :
    Invocation γ p name (.ptr a :: args) m P k vs Q := by
  intro i order stack hd
  refine Rule.lift (exit := .value v) (out := padded m n) (step hd ordinary space) ?_
  iintro ⟨W,H⟩
  imodintro
  isplitl [W]
  · iapply heap_retired runtime n $$ W
  · iapply finish $$ H

end OrdinaryEffect
end Theseus.Framework
