import OwnedCall
import Theseus.Framework.SelectionMode
import Theseus.Applications.OwnerBasic
import Theseus.Library.Unique.Links

noncomputable section
namespace TransferCheck.Custody
open Theseus Logic Logic.Indexed Library.Unique Framework Applications Iris

theorem provider {p : Program} (link : Header.Linked library p) :
    Checked p Owner.representation := checked (Owner.giveUp link)

theorem linked : Checked programA Owner.representation := provider linkA

def ctor := cpp_select% (definition programA moveName)
def operand : Expr :=
  match (Occurrence.Node.stmt ctor.fn.body).atPath [0,0] with
  | some (.expr arg) => arg
  | _ => default

abbrev AtCall (e : Expr) := Occurrence.At programA ⟨``ctor,[0,0]⟩ moveName ctor.signature 2 (.expr e)

def selected : AtCall operand := ⟨ctor,rfl,rfl,rfl,rfl⟩

def site := "examples/library/unique_int.hpp:10:47"
def bound : AtCall (.call ⟨.ptr .int,.prvalue,site⟩ releaseName
    [.unary ⟨.ptr Library.Unique.ty,.prvalue,site⟩ "&" false
      (.var ⟨Library.Unique.ty,.lvalue,site⟩ "d2")]) :=
  ⟨ctor,rfl,rfl,rfl,rfl⟩

/-- The receiver of other.release() is a reference to the source owner.
    The invocation is entered using its original caller and operand stack. -/
theorem inMove {γ : GName} {m : Memory} {s : Site} {h : Holding} {k : Code} {vs : Stack}
    (ordinary : Object.Ordinary k) (valid : Owner.representation.valid m s h)
    (lookup : m.lookup "d2" = .ok (.loc s.loc)) (space : m.blocks.size + 2 ≤ 2^31) :
    Rule γ programA (.live (.eval operand :: k) vs m) m (Owner.representation.own γ s h)
      k vs (report Owner.representation γ m s h) :=
  evaluate selected bound linked ordinary valid lookup space

#print axioms provider
#print axioms linked
#print axioms inMove
end TransferCheck.Custody
