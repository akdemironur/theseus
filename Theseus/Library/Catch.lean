import Theseus.Library.Dynamic.Rollback

/-! A scalar exception has a storage ticket and an initialized integer
ticket. A catch by value appends a distinct local. Both must be retired,
while earlier holes and unrelated live blocks remain undisturbed. -/
noncomputable section
namespace Theseus.Library.Catch
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback Iris Iris.BI
local bi (IProp CppGF)

def object (j : Nat) : ExceptionObject := ⟨.int,.loc ⟨j,0⟩⟩
def rights (γ : GName) (j : Nat) (x : Int) :=
  iprop(owner γ j .exception .int 1 ∗ slice γ ⟨j,0⟩ 0 [x])
def caught (m : Memory) (id : String) (x : Int) : Memory :=
  { blocks := m.blocks.push (some {errorBlock x with storage := .auto}),
    scopes := {names := [(id,⟨m.blocks.size,0⟩)], owned := [m.blocks.size]} :: m.scopes }
def padded (m : Memory) : Memory := {m with blocks := m.blocks.push none}

variable {m : Memory} {p : Program} {γ : GName} {j : Nat} {x : Int}
  {id pos : String} {k : Code} {vs : Stack}

theorem issue (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    heap γ m ⊢ |==> (heap γ (install m (errorBlock x)) ∗ rights γ m.blocks.size x) := by
  have a : Allocation (install m (errorBlock x)) m.blocks.size (errorBlock x)
      .exception .int 1 := ⟨nz,installed _ _,rfl,rfl,rfl⟩
  refine fresh_array (xs := [x]) (by simp) a ?_ ?_ rt
  · rintro (_|i) y h
    · simp at h
      subst y
      exact ⟨nz,a.present,by exact Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    · simp at h
  · intro l b hb
    have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    simp [install,Array.getElem?_push,Nat.ne_of_lt lt,hb]

theorem prior (lt : j < m.blocks.size) : (padded m).blocks[j]? = m.blocks[j]? := by
  simp [padded,Array.getElem?_push,Nat.ne_of_lt lt]

theorem retire (nz : j ≠ 0) (present : m.blocks[j]? = some (some (errorBlock x)))
    (rt : m.constantFloor = none) :
    heap γ m ∗ rights γ j x ⊢ |==> heap γ (released (padded m) j) := by
  have a : Allocation (padded m) j (errorBlock x) .exception .int 1 :=
    ⟨nz,(prior (Array.getElem?_eq_some_iff.mp present).choose).trans present,rfl,rfl,rfl⟩
  have keep : heap γ m ⊢ heap γ (padded m) :=
    heap.transport (fun _ _ h => (prior (Array.getElem?_eq_some_iff.mp h).choose).trans h) rt
  unfold rights
  iintro ⟨W,R⟩
  ihave W := keep $$ W
  iapply retire_array (xs := [x]) (g := 0) a (released_at a.present)
    (fun _ => released_other _) rt $$ [$W $R]

theorem bind (space : m.blocks.size < 2^31) :
    m.enter.bind id false (.num x) (some .int) = .ok (caught m id x) := by
  simp [Memory.bind,Memory.reserve,Memory.enter,Nat.not_le.mpr space,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem leave : (caught m id x).leave = padded m := by
  have plain : Dynamic.Plain {errorBlock x with storage := .auto} :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let tmp := install m {errorBlock x with storage := .auto}
  have pres : tmp.blocks[m.blocks.size]? = some (some {errorBlock x with storage := .auto}) :=
    installed _ _
  have eq : (caught m id x).leave = tmp.expire m.blocks.size := by
    simp [Memory.leave,caught,errorBlock]
    rfl
  rw [eq,plain.expire pres]
  simp [released,tmp,install,padded,Array.setIfInBounds,Array.set_push]

theorem release (present : m.blocks[j]? = some (some (errorBlock x)))
    (free : held (object j) (.jump .ret :: k) = false) :
    releaseException (object j) (.jump .ret :: k) vs m =
      .live (.jump .ret :: k) vs (released m j) := by
  have plain : Dynamic.Plain (errorBlock x) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [releaseException,free]
  simp [exceptionDtor,object,present,Memory.endException,plain.expire present,
    show (Storage.exception == Storage.exception) = true by rfl,
    show (errorBlock x).storage = .exception from rfl,show (errorBlock x).destructor = none from rfl,
    Bind.bind,Option.bind]

def read (id pos : String) :=
  Expr.cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (.var ⟨.int,.lvalue,pos⟩ id)

theorem read_param (nz : m.blocks.size ≠ 0) :
    Eval p (read id pos) (caught m id x).enter (.num x) (caught m id x).enter := by
  refine Eval.cast (v := .loc ⟨m.blocks.size,0⟩) (Eval.var ?_) (by decide) ?_
  · simp [Memory.lookup,caught,Memory.enter,List.findSome?,List.lookup,Pure.pure,Except.pure]
  · simp [castValue,Memory.load,Memory.element,Memory.storageAt,Memory.accessFault,
      Memory.cellPhase,Memory.enter,caught,errorBlock,nz]

def handler (id pos : String) : Handlers :=
  [(some ⟨id,.int,false⟩,.block [.ret (some (read id pos))])]

theorem return_value (present : m.blocks[j]? = some (some (errorBlock x)))
    (nz : j ≠ 0) (space : m.blocks.size < 2^31)
    (free : held (object j) (.jump .ret :: k) = false) :
    To p (.live (.propagate (object j) :: .handler (handler id pos) vs :: k) [] m)
      (.live (.jump .ret :: k) (.num x :: vs) (released (padded m) j)) := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have load : m.load (object j).loc = .ok (.num x) := by
    simp [Memory.load,object,Memory.element,Memory.storageAt,present,Memory.accessFault,
      Memory.cellPhase,errorBlock,nz]
  unfold handler
  refine (Arguments.catchInt rfl load (bind space)).trans ?_
  refine Arguments.block.trans ((Arguments.ret (read_param (by omega))).trans ?_)
  refine (Arguments.jumpScope rfl).trans ((Arguments.jumpScope (by simp [Memory.actions,Memory.interleaveExits,Memory.enter,Memory.leave,caught])).trans ?_)
  change To p (.live (.jump .ret :: .endCatch (object j) :: k) (.num x :: vs)
    (caught m id x).leave) _
  rw [leave]
  exact Arguments.endCaught (release ((prior lt).trans present) free)

end Theseus.Library.Catch
