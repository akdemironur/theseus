import Theseus.Library.Reverse.Expressions

/-! A scalar local occupying its own lexical scope. Its initializer runs
after reservation. Stores into older blocks commute with this extension. -/

namespace Theseus.Library.Reverse
open Logic Logic.Indexed

def reserved (id : String) : Block :=
  { storage := .auto, size := 1, ty := some .int, fill := .uninit, cells := ∅
    phase := .reserved, localDecl := some id }

def initialized (id : String) (x : Int) : Block :=
  { reserved id with phase := .live, cells := (reserved id).cells.insert 0 (.num x) }

def localAddr (m : Memory) : Addr := ⟨m.blocks.size, 0⟩

def localMem (m : Memory) (id : String) (b : Block) : Memory :=
  ⟨m.blocks.push (some b),
    {names := [(id, localAddr m)], owned := [m.blocks.size]} :: m.scopes⟩

variable {s : Source} {p : Program} {m : Memory} {v : Vars} {i n g : Nat}
  {bi bn b : Block} {id : String} {x y : Int}

theorem local_reserve (m : Memory) (id : String) (room : m.blocks.size < 2^31) :
    m.enter.reserveLocal ⟨id,.int,false⟩ =
      .ok (localMem m id (reserved id), localAddr m) := by
  have ok : ¬ m.blocks.size ≥ 2^31 := Nat.not_le.mpr room
  simp [Memory.reserveLocal, Memory.enter, Memory.reserve, ok, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
  rfl

theorem local_init (id : String) (x : Int) (nz : m.blocks.size ≠ 0) :
    (localMem m id (reserved id)).initScalar (localAddr m) (.num x) =
      .ok (localMem m id (initialized id x)) := by
  simp [Memory.initScalar, Memory.element, Memory.storageAt, localMem, localAddr, nz,
        Bind.bind, Except.bind, Pure.pure, Except.pure, initialized, reserved,
        Array.setIfInBounds, Array.set_push]

theorem local_leave (m : Memory) (id : String) (x : Int) :
    (localMem m id (initialized id x)).leave = {m with blocks := m.blocks.push none} := by
  simp [Memory.leave, Memory.expire, Memory.retire, localMem, initialized, reserved,
        Array.setIfInBounds, Array.set_push]

theorem local_slot (id : String) (x : Int) (nz : m.blocks.size ≠ 0)
    (runtime : m.constantFloor = none) :
    Slot (localMem m id (initialized id x)) (localAddr m) (initialized id x)
      (initialized id x).generation .int .live (.num x) := by
  refine ⟨nz,by simp [localMem,localAddr],Nat.zero_lt_one,rfl,rfl,rfl,?_,trivial,?_⟩
  · simp [localAddr,initialized]
  · simpa [Memory.constantFloor,localMem,List.findSome?] using runtime

theorem local_lookup (m : Memory) (id : String) (b : Block) :
    (localMem m id b).lookup id = .ok (.loc (localAddr m)) := by
  simp [Memory.lookup,localMem,List.lookup]
  rfl

theorem local_lookup_other {other : String} (ne : id ≠ other) :
    (localMem m id b).lookup other = m.lookup other := by
  simp [Memory.lookup,localMem,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne)]

theorem local_preserves {a : Addr} {c : Block} {t : Ty} {w : Value} (id : String) (b : Block)
    (h : Slot m a c g t .live w) : Slot (localMem m id b) a c g t .live w := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  refine h.transport ?_ ?_
  · simp [localMem,Array.getElem?_push,Nat.ne_of_lt lt]
  · simpa [Memory.constantFloor,localMem,List.findSome?] using h.runtime

theorem put_local {a : Addr} {c : Block} {t : Ty} {w z : Value}
    (h : Slot m a c g t .live w) :
    put (localMem m id b) a c z = localMem (put m a c z) id b := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  have lt' : a.block < m.blocks.size + 1 := by omega
  simp [put, localMem, localAddr, Array.setIfInBounds, Array.set_push, lt, lt']

theorem At.nz (h : At s m v i n bi bn) : m.blocks.size ≠ 0 := by
  have := (Array.getElem?_eq_some_iff.mp h.left.present).choose
  omega

theorem At.temp (h : At s m v i n bi bn) (b : Block) :
    At s (localMem m s.tmpId b) v i n bi bn := by
  have fresh := h.fresh
  simp at fresh
  obtain ⟨bp,hp⟩ := h.pointer
  exact ⟨(local_lookup_other fresh.1).trans h.dataName,
    (local_lookup_other fresh.2.1).trans h.nName, (local_lookup_other fresh.2.2).trans h.iName,
    ⟨bp,local_preserves _ _ hp⟩,local_preserves _ _ h.right,local_preserves _ _ h.left,
    h.apart,h.fresh⟩

theorem At.save (h : At s m v i n bi bn) (room : m.blocks.size < 2^31)
    (lhs : Slot m (v.loc i) b g .int .live (.num x)) (scalar : b.elements = none) :
    Exec p s.save m.enter (localMem m s.tmpId (initialized s.tmpId x)) := by
  let before := h.temp (reserved s.tmpId)
  have cell := local_preserves s.tmpId (reserved s.tmpId) lhs
  exact exec_decl_cast (local_reserve m s.tmpId room)
    (eval_read (before.access 5 15 before.iName before.left cell scalar) cell (by intro e; cases e))
    (local_init _ _ h.nz)

theorem exec_init (s : Source) (room : m.blocks.size < 2^31) (nz : m.blocks.size ≠ 0) :
    Exec p s.init m.enter (localMem m s.iId (initialized s.iId 0)) := by
  intro k vs
  refine Arguments.seq.trans (Arguments.declLit (local_reserve m s.iId room) ?_)
  have lit : literal (s.info 2 11) 0 = .num 0 := by change convert .int 0 = _; rfl
  rw [lit]
  exact local_init _ _ nz

end Theseus.Library.Reverse
