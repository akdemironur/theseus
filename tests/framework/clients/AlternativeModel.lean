import Alternative
import AccumulatorPublic
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Library.Direct
import Theseus.Logic.ManyRules
import Theseus.Logic.CheckedBatch

/-! A representation with a fixed base and a separate mutable count.
    The client observes their sum. Both scalar permissions survive refusal. -/
namespace Accumulator.Alt
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def advanceDef := cpp_select%
  (select Pair.alternative_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def getDef := cpp_select%
  (select Pair.alternative_declarations (.method "Accumulator" "get") (some "int () const noexcept"))
def baseDef := cpp_select% (field Pair.alternative_declarations "Accumulator" "base")
def acceptedDef := cpp_select% (field Pair.alternative_declarations "Accumulator" "accepted")
def cls := baseDef.layout.owner

theorem layout :
    Pair.alternative.records[0]? = some baseDef.layout.record ∧
    baseDef.layout.record = acceptedDef.layout.record ∧
    baseDef.layout.record.fields = [baseDef.field,acceptedDef.field] ∧
    baseDef.slot = 0 ∧ acceptedDef.slot = 1 ∧ baseDef.field.ty = .int ∧
    acceptedDef.field.ty = .int ∧ baseDef.field.isRef = false ∧ acceptedDef.field.isRef = false ∧
    baseDef.layout.record.dtor = none ∧ Pair.alternative.funcs[1]? = some advanceDef.fn ∧
    Pair.alternative.funcs[2]? = some getDef.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Site where
  id : String
  root : Nat
  first : Nat
  second : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.base (s : Site) : Addr := ⟨s.first,0⟩
def Site.accepted (s : Site) : Addr := ⟨s.second,0⟩
def Site.header (s : Site) : Block :=
  { storage := .auto, ty := some (.record cls), localDecl := some s.id,
    size := 1, fill := .uninit, cells := ∅, recordBytes := 8,
    fields := [⟨baseDef.field.id,false,some s.base,0⟩,⟨acceptedDef.field.id,false,some s.accepted,4⟩] }

def Site.member (s : Site) (i : Nat) (cells : Std.TreeMap Nat Value) : Block :=
  { storage := .member, ty := some .int, position := some (s.root,i*4),
    size := 1, fill := .uninit, cells }

structure Supports (m : Memory) (s : Site) : Prop where
  direct : Method.Direct m s.loc s.header cls
  before : s.root < s.first
  ordered : s.first < s.second
  first : ∃ cells, m.blocks[s.first]? = some (some (s.member 0 cells))
  second : ∃ cells, m.blocks[s.second]? = some (some (s.member 1 cells))

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def resources (s : Site) (b x : Int) : Batch :=
  [(ownerKey s.root,.owner .auto (.record cls) 1),
   (ownerKey s.first,.owner .member .int 1),
   (cellKey s.base,intEntry 0 b),
   (ownerKey s.second,.owner .member .int 1),
   (cellKey s.accepted,intEntry 0 x)]

def own (γ : GName) (s : Site) (n : Int) := iprop(
  ∃ b x : Int, ⌜0 ≤ b ∧ 0 ≤ x ∧ b+x = n⌝ ∗ tickets γ (resources s b x))

def view : View Site where
  loc := Site.loc
  supports := Supports
  own := own
  writes s j := j = s.second

end
end Accumulator.Alt
