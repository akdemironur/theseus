import B
import ClientTransferB
import ClientRecoverB
import BadOwnerB
import BadTransferB
import BadRecoverB
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Header

/-! Compare complete imported programs and declaration tables. In particular,
    both writes are unchanged and both original client bodies stay identical. -/
namespace Owner.Bad
open Theseus Theseus.Framework
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def original := cpp_select% (select Pair.b_declarations
  (.method "OwnerCell" "transfer_to") (some "bool (OwnerCell &) noexcept"))
def changed := cpp_select% (select Pair.badOwnerB_declarations
  (.method "OwnerCell" "transfer_to") (some "bool (OwnerCell &) noexcept"))
def first := cpp_select% (select Pair.badTransferB_declarations
  (.method "OwnerCell" "transfer_to") (some "bool (OwnerCell &) noexcept"))
def retry := cpp_select% (select Pair.badRecoverB_declarations
  (.method "OwnerCell" "transfer_to") (some "bool (OwnerCell &) noexcept"))

def flag (n : Int) := Expr.lit ⟨.bool,.prvalue,"examples/deterministic/b/owner.hpp:20:12"⟩ n

def finish (fn : Func) (n : Int) : Func :=
  match fn.body with
  | .seq [.block [test,write,clear,_]] =>
    {fn with body := .seq [.block [test,write,clear,.ret (some (flag n))]]}
  | _ => {fn with body := .skip}

def replace (p : Program) (n : Int) := {p with funcs := p.funcs.set 3 (finish original.fn n)}

theorem declarations :
    Pair.badOwnerB_declarations.files = Pair.b_declarations.files ∧
    Pair.badTransferB_declarations.files = Pair.clientTransferB_declarations.files ∧
    Pair.badRecoverB_declarations.files = Pair.clientRecoverB_declarations.files ∧
    changed.key = original.key ∧ changed.signature = original.signature ∧
    Pair.badOwnerB.records = Pair.b.records := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selection :
    Pair.b.funcs[3]? = some original.fn ∧ Pair.badOwnerB.funcs[3]? = some changed.fn ∧
    first.fn = changed.fn ∧ retry.fn = changed.fn ∧
    original.fn = finish original.fn 1 ∧ changed.fn = finish original.fn 0 ∧
    (Occurrence.Node.stmt original.fn.body).atPath [0,3,0] = some (.expr (flag 1)) ∧
    (Occurrence.Node.stmt changed.fn.body).atPath [0,3,0] = some (.expr (flag 0)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exactEdit :
    Pair.badOwnerB = replace Pair.b 0 ∧
    Pair.badTransferB = replace Pair.clientTransferB 0 ∧
    Pair.badRecoverB = replace Pair.clientRecoverB 0 ∧
    replace Pair.badOwnerB 1 = Pair.b ∧
    replace Pair.badTransferB 1 = Pair.clientTransferB ∧
    replace Pair.badRecoverB 1 = Pair.clientRecoverB := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem callers :
    (Pair.badTransferB.funcs.find? (·.name == "main")) =
      Pair.clientTransferB.funcs.find? (·.name == "main") ∧
    (Pair.badRecoverB.funcs.find? (·.name == "main")) =
      Pair.clientRecoverB.funcs.find? (·.name == "main") := ⟨rfl,rfl⟩

theorem linked :
    Header.Linked Pair.badOwnerB Pair.badTransferB ∧ Header.Linked Pair.badOwnerB Pair.badRecoverB := by
  constructor <;> constructor <;> first | rfl | decide +kernel

theorem wrong : original.fn ≠ changed.fn := by
  intro same
  have eq := congrArg (fun f : Func => (Occurrence.Node.stmt f.body).atPath [0,3,0]) same
  change some (Occurrence.Node.expr (flag 1)) = some (.expr (flag 0)) at eq
  unfold flag at eq
  cases eq

theorem stale :
    ¬ Header.Linked Pair.b Pair.badTransferB ∧ ¬ Header.Linked Pair.b Pair.badRecoverB := by
  constructor
  · intro link
    have bad : some changed.fn = some original.fn := link.function original.found
    exact wrong (Option.some.inj bad.symm)
  · intro link
    have bad : some changed.fn = some original.fn := link.function original.found
    exact wrong (Option.some.inj bad.symm)

#print axioms declarations
#print axioms selection
#print axioms exactEdit
#print axioms callers
#print axioms linked
#print axioms wrong
#print axioms stale
end Owner.Bad
