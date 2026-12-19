import Theseus.Library.Mini.TrackedInit
import Theseus.Library.Mini.Automatic
import Theseus.Library.RecordLocal

/-! A local plan and a local tracked value each occupy five indices,
including retired parameter storage. Even the plan's implicit destructor
participates in lexical exit order. -/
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

def Item.localHeader (x : Item) (id : String) (phase := Phase.live) : Block :=
  {x.header phase with storage := .auto, destructor := none, localDecl := some id}

structure LocalItem (m : Memory) (r : Plan) (x : Item) (id : String) : Prop where
  direct : Method.Direct m x.loc (x.localHeader id .live) trackedCls
  members : Tracked.Members m r x

theorem LocalItem.transport {m out : Memory} {r : Plan} {x : Item} {id : String}
    (h : LocalItem m r x id) (keep : ∀ j, x.owns j → Kept m out j)
    (rt : out.constantFloor = none) : LocalItem out r x id :=
  ⟨kept_direct h.direct (keep _ ⟨Nat.le_refl _,by simp [Item.loc]⟩) rt,
    h.members.transport keep rt⟩

def LocalPlan.stmt (f : Fresh) (i : Info) :=
  Stmt.seq [.decl (RecordLocal.binding f.id planCls) (.construct i Source.planCtorName [])]

def LocalTracked.stmt (f : Fresh) (i j k : Info) (r : Plan) (n : Int) :=
  Stmt.seq [.decl (RecordLocal.binding f.id trackedCls)
    (.construct i trackedCtorName [.lit j n,.var k r.id])]

end Theseus.Library.Mini
