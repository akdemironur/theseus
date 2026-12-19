import Theseus.Library.StableLocal

/-! A first pointer declaration in a fresh scope. The initializer runs
after reservation. Reading and retiring the local do not require a live
pointee. The caller must independently justify any dereference. -/
namespace Theseus.Library.PointerLocal
open Logic Logic.Indexed

def addr (m : Memory) : Addr := ⟨m.blocks.size,0⟩

def reserved (id : String) (t : Ty) : Block :=
  {storage := .auto, phase := .reserved, localDecl := some id, ty := some (.ptr t),
   size := 1, fill := .uninit, cells := ∅}

def filled (id : String) (t : Ty) (a : Addr) : Block :=
  {(reserved id t) with phase := .live, cells := (reserved id t).cells.insert 0 (.ptr a)}

def place (m : Memory) (id : String) (b : Block) : Memory :=
  ⟨m.blocks.push (some b), {names := [(id,addr m)],owned := [m.blocks.size]} :: m.scopes⟩

variable {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr}
  {i j : Info} {e : Expr} {d : Addr} {b : Block} {g : Nat} {u : Ty} {w : Value}

theorem reserve (room : m.blocks.size < 2^31) :
    m.enter.reserveLocal ⟨id,.ptr t,false⟩ = .ok (place m id (reserved id t),addr m) := by
  have small : ¬2147483648 ≤ m.blocks.size := Nat.not_le_of_lt room
  simp [Memory.reserveLocal,Memory.enter,Memory.reserve,small]
  rfl

theorem init (nz : m.blocks.size ≠ 0) :
    (place m id (reserved id t)).initScalar (addr m) (.ptr a) =
      .ok (place m id (filled id t a)) := by
  simp [Memory.initScalar,Memory.element,Memory.storageAt,place,addr,nz,
    Bind.bind,Except.bind,Pure.pure,Except.pure,filled,reserved,Array.setIfInBounds,Array.set_push]

theorem inventory {block : Block} (kind : block.storage = .auto) :
    SameInventory m (place m id block) :=
  .auto rfl kind

variable {k : Code} {vs : Stack}

theorem begin {cast : String} (room : m.blocks.size < 2^31) :
    Stable p (.live (.exec (.decl ⟨id,.ptr t,false⟩ (.cast i cast e)) :: k) vs m.enter)
      (.live (.eval (.cast i cast e) :: .initLocal i ⟨id,.ptr t,false⟩ (addr m) :: k) vs
        (place m id (reserved id t))) := by
  refine Stable.one ?_ rfl ((SameInventory.scopes (out := m) rfl).trans (inventory rfl))
  change [startLocal ⟨id,.ptr t,false⟩ (.cast i cast e) k vs m.enter] = _
  simp [startLocal,arrayType,reserve room,Expr.info]

theorem finish (nz : m.blocks.size ≠ 0) :
    Stable p (.live (.initLocal i ⟨id,.ptr t,false⟩ (addr m) :: k) (.ptr a :: vs)
      (place m id (reserved id t))) (.live k vs (place m id (filled id t a))) := by
  refine Stable.one ?_ rfl ((inventory rfl).symm.trans (inventory rfl))
  change [finishLocal i ⟨id,.ptr t,false⟩ (addr m) k (.ptr a :: vs)
    (place m id (reserved id t))] = _
  simp [finishLocal,pop,init nz,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem stable_declare {cast : String} (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (read : Stable.Eval p (.cast i cast e) (place m id (reserved id t)) (.ptr a)
      (place m id (reserved id t))) :
    Stable.Exec p (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)]) m.enter
      (place m id (filled id t a)) := by
  intro k vs
  exact Stable.seq.trans ((begin room).trans ((read _ _).trans (finish nz)))

theorem declare {cast : String} (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0)
    (read : Eval p (.cast i cast e) (place m id (reserved id t)) (.ptr a)
      (place m id (reserved id t))) :
    Exec p (.seq [.decl ⟨id,.ptr t,false⟩ (.cast i cast e)]) m.enter (place m id (filled id t a)) := by
  intro k vs
  refine Arguments.seq.trans ?_
  exact (begin room).to.trans ((read _ _).trans (finish nz).to)

theorem prior (id : String) (b : Block) {n : Nat} (lt : n < m.blocks.size) :
    (place m id b).blocks[n]? = m.blocks[n]? := by
  simp [place,Array.getElem?_push,Nat.ne_of_lt lt]

theorem runtime (id : String) (b : Block) (rt : m.constantFloor = none) :
    (place m id b).constantFloor = none := by
  simpa [place,Memory.constantFloor,List.findSome?] using rt

theorem slot (id : String) (block : Block) (h : Slot m d b g u .live w) :
    Slot (place m id block) d b g u .live w :=
  h.transport (prior _ _ (Array.getElem?_eq_some_iff.mp h.present).choose)
    (runtime _ _ h.runtime)

theorem commute (id : String) (block : Block) (v : Value) (h : Slot m d b g u .live w) :
    put (place m id block) d b v = place (put m d b v) id block := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  have lt' : d.block < m.blocks.size+1 := by omega
  simp [place,addr,put,Array.setIfInBounds,Array.set_push,lt,lt']

theorem stable_read (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    let mem := place m id (filled id t a)
    Stable.Eval p (.cast i "LValueToRValue" (.var j id)) mem (.ptr a) mem := by
  intro mem
  have name : mem.lookup id = .ok (.loc (addr m)) := by
    simp [mem,place,Memory.lookup,List.lookup]
    rfl
  have h : Slot mem (addr m) (filled id t a) 0 (.ptr t) .live (.ptr a) :=
    ⟨nz,by simp [mem,addr,place],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime _ _ rt⟩
  exact Stable.eval_read (Stable.Eval.var name) h (by intro eq; cases eq)

theorem read (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    let mem := place m id (filled id t a)
    Eval p (.cast i "LValueToRValue" (.var j id)) mem (.ptr a) mem :=
  (stable_read nz rt).plain

theorem leave :
    (place m id (filled id t a)).leave = Method.padded m 1 := by
  simp [Memory.leave,Memory.expire,Memory.retire,place,filled,reserved,
    Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]

theorem stable_leave :
    Stable p (.live (.leave :: k) vs (place m id (filled id t a)))
      (.live k vs (Method.padded m 1)) := by
  refine Stable.leave ?_ leave ((inventory rfl).symm.trans Method.pad_inventory)
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,place,empty]

end Theseus.Library.PointerLocal
