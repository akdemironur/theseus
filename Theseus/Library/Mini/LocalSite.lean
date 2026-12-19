import Theseus.Library.Mini.Automatic
import Theseus.Library.RecordLocal

/-! A named plan and a tracked source have the same extent including
retired constructor slots. They differ in the number of live fields
and in the destructor scheduled by a successful declaration. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

namespace Fresh

variable (f : Fresh)
def plan : Plan := ⟨f.id,f.bs.size⟩
def item (n : Int) : Item := ⟨f.bs.size,n⟩
def planScope := Memory.schedule f.named f.site.loc ""
def trackedScope := Memory.schedule f.named f.site.loc trackedDtorName

def blank (t : Ty) : Block := {f.reserved with ty := some t}
def dest (t : Ty) : Memory := ⟨f.bs.push (some (f.blank t)),f.named :: f.rest⟩

theorem reserve_record (cls : String) (space : f.bs.size + 5 ≤ 2^31) :
    f.before.reserveLocal (RecordLocal.binding f.id cls) =
      .ok (f.dest (.record cls),f.site.loc) := by
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,RecordLocal.binding,Memory.reserve,limit,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  rfl
end Fresh

structure LocalEffect (f : Fresh) (out : Memory) (sc : Scope) : Prop where
  scopes : out.scopes = sc :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = f.bs.size + 5
  retired : out.blocks[f.bs.size+4]? = some none
  extra : sc = f.trackedScope → out.blocks[f.bs.size+3]? = some none
  other : ∀ j : Nat, j < f.bs.size → out.blocks[j]? = f.bs[j]?

def LocalPlan.stmt (f : Fresh) (i : Info) :=
  Stmt.seq [.decl (RecordLocal.binding f.id planCls) (.construct i "_ZN10GrowthPlanC1Ev" [])]

def LocalTracked.stmt (f : Fresh) (i j k : Info) (r : Plan) (n : Int) :=
  Stmt.seq [.decl (RecordLocal.binding f.id trackedCls)
    (.construct i trackedCtorName [.lit j n,.var k r.id])]

end Theseus.Library.Mini
