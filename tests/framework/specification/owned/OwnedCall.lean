import OwnedRelease
import Theseus.Framework.Occurrence

/-! Open expression proof at an imported method call inside a constructor.
    The parameter binds a reference and may differ from the caller's local owner name. -/
noncomputable section
namespace TransferCheck.Custody
open Theseus Logic Logic.Indexed Library.Unique Framework Iris

theorem evaluate {p : Program} {V : View} {γ : GName} {s : Site} {h : Holding}
    {m : Memory} {k : Code} {vs : Stack} {i arg : Info} {id loc : String}
    {key : String} {sig : Signature} {pos : Nat} {site : Occurrence} {term : Expr}
    (use : Occurrence.At p site key sig pos (.expr term))
    (shape : Occurrence.At p site key sig pos
      (.expr (.call i releaseName [.unary ⟨.ptr Library.Unique.ty,.prvalue,loc⟩ "&" false (.var arg id)])))
    (checkedCall : Checked p V) (ordinary : Object.Ordinary k)
    (valid : V.valid m s h) (lookup : m.lookup id = .ok (.loc s.loc))
    (space : m.blocks.size + 2 ≤ 2^31) :
    Rule γ p (.live (.eval term :: k) vs m) m (V.own γ s h) k vs (report V γ m s h) := by
  rw [Occurrence.Node.expr.inj (use.unique shape)]
  exact (checkedCall γ m s h k vs ordinary valid space).nullary
    (Object.addressOf (.var lookup) (V.address valid.1))

#print axioms evaluate
end TransferCheck.Custody
