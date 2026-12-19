import Theseus.Applications.ChainAccess

/-! Re-establish the public view once after an arbitrary change to the
    represented nodes. This law handles methods without an external output
    cell. The returned footprints may differ, e.g. after reclamation. -/
noncomputable section
namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Offers (p : Program) (op : IntList.Action) :=
  ∀ γ m s xs k vs, Object.Ordinary k → concrete.live m s xs → op.valid s xs →
    m.blocks.size + op.cost xs ≤ 2^31 →
    Invocation γ p op.name (op.args s) m iprop(concrete.own γ s xs ∗ op.input γ)
      k vs (post concrete γ m s xs op)

def Path (p : Program) (op : IntList.Action) (result : Memory → Site → List Node → Memory) :=
  ∀ {m s xs}, Ready m s xs → Guarded m → op.valid s xs → m.blocks.size + op.cost xs ≤ 2^31 →
    ∀ {i k order args vs}, gather order args = (op.args s,vs) →
      dispatchPhase m (.loc s.loc) k = .loc s.loc →
      To p (.live (.invoke i op.name order :: k) args m)
        (.live k (op.result xs :: vs) (result m s xs))

theorem realize {p : Program} {op : IntList.Action} (result : Memory → Site → List Node → Memory)
    (closed : ∀ j, ¬op.extra j) (stable : ∀ γ xs, op.output γ xs = op.input γ)
    (valid : ∀ {m s xs}, Ready m s xs → Ready (result m s xs) s (op.next m xs))
    (effect : ∀ {m s xs}, Ready m s xs → Effect m (result m s xs) s xs op)
    (proof : Path p op result) : Offers p op := by
  intro γ m s xs k vs ordinary live ok room i order args given
  have layout : Layout m s xs := live.1
  have see : heap γ m ∗ (concrete.own γ s xs ∗ op.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,P,-⟩
    iapply representation.ready layout $$ [$W $P]
  apply Rule.inspect see
  intro before
  have spec := effect before
  have after := valid before
  apply Rule.lift (exit := .value (op.result xs)) (out := result m s xs)
    (proof before live.2.1 ok room given (ordinary m _))
  have change := representation.exchange (γ := γ) layout after (fun _ => IntList.Action.source)
    (fun j lt away => spec.same j lt away (closed _))
  dsimp only [post,concrete]
  rw [stable]
  iintro ⟨W,R,X⟩
  imod change $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,after.live (spec.dead 0 live.2.1),spec⟩

end Theseus.Applications.Nodes
