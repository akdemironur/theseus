import PairedStart

/-! Physical support after two automatic objects have been constructed.
The stored integer and local names come from the decoded shape. Distinct
names are required only when looking up the first local through the second.
The previous blocks, scopes and allocations may belong to an arbitrary caller. -/
noncomputable section
namespace DerivedPair.Shape
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

variable {r : Shape} {m : Memory} {f : String} {j : Nat}

theorem initSize (r : Shape) (m : Memory) (f : String) :
    (r.init m f).blocks.size = m.blocks.size + 2 := by
  simp [init,Dynamic.install,reserved,reserve]

theorem waitingSize (r : Shape) (m : Memory) (f : String) :
    (r.waiting m f).blocks.size = m.blocks.size + 6 := by
  simp [waiting,reserve,builtSize]

theorem sameLeft (before : j < m.blocks.size) :
    (r.built m f).blocks[j]? = m.blocks[j]? := by
  unfold built
  rw [Destination.other _ (by rw [initSize]; omega) (Nat.ne_of_lt before)]
  have next : j ≠ m.blocks.size + 1 := by omega
  simp only [init,Dynamic.install,reserved,reserve,Array.getElem?_push,
    Array.size_push,next,Nat.ne_of_lt before,↓reduceIte]

theorem sameRight (before : j < m.blocks.size + 5) :
    (r.done m f).blocks[j]? = (r.built m f).blocks[j]? := by
  unfold done
  rw [Destination.other _ (by rw [waitingSize]; omega) (Nat.ne_of_lt before)]
  simp only [waiting,reserve,Array.getElem?_push,builtSize,Nat.ne_of_lt before,↓reduceIte]

theorem prior (before : j < m.blocks.size) :
    (r.done m f).blocks[j]? = m.blocks[j]? :=
  (sameRight (by omega)).trans (sameLeft before)

theorem runtime (rt : m.constantFloor = none) : (r.done m f).constantFloor = none :=
  (rightReserved rt).publishedRuntime _ _

theorem payloadSlot (rt : m.constantFloor = none) :
    Slot (r.done m f) ⟨m.blocks.size + 1,0⟩ (Dynamic.scalar r.payload) 0 .int .live
      (.num r.payload) := by
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  change (r.done m f).blocks[m.blocks.size + 1]? = _
  rw [sameRight (by omega),built,Destination.other _ (by rw [initSize]; omega)
    (show m.blocks.size + 1 ≠ m.blocks.size by omega)]
  simp only [init,Dynamic.install,reserved,reserve,Array.getElem?_push,Array.size_push,↓reduceIte]

theorem sourceReady (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    Owner.Move.Ready f (r.done m f) (r.source m) (some (m.blocks.size + 1)) := by
  let v := Value.ptr ⟨m.blocks.size + 1,0⟩
  have header := (leftReserved (r := r) (f := f) nz rt).publishedHeader v 2
  have field := (r.firstDest m f).publishedField (r.init m f) v 2
  rw [initSize] at field
  simp only [Destination.site,initSize] at header
  have head : (r.done m f).blocks[(r.source m).root]? =
      some (some ((Owner.Move.site f (r.source m)).header .live)) :=
    (sameRight (by change m.blocks.size < m.blocks.size + 5; omega)).trans header
  have mem : (r.done m f).blocks[(r.source m).member]? =
      some (some ((r.source m).block v)) :=
    (sameRight (by change m.blocks.size + 2 < m.blocks.size + 5; omega)).trans field
  refine ⟨⟨nz,Nat.lt_succ_of_lt (Nat.lt_succ_self _),head,⟨_,mem⟩,?_⟩,
    ⟨Nat.succ_ne_zero _,mem,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩⟩
  exact ⟨Dynamic.scalar r.payload,
    ⟨Nat.succ_ne_zero _,(payloadSlot (r := r) (f := f) rt).present,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem receiverReady (rt : m.constantFloor = none) :
    Owner.Move.Ready f (r.done m f) (r.receiver m) none := by
  have header := (rightReserved (r := r) (f := f) rt).publishedHeader (.ptr .null) 2
  have field := (r.secondDest m f).publishedField (r.waiting m f) (.ptr .null) 2
  rw [waitingSize] at field
  simp only [Destination.site,waitingSize] at header
  exact ⟨⟨Nat.succ_ne_zero _,Nat.lt_succ_self _,header,⟨_,field⟩,trivial⟩,
    ⟨Nat.succ_ne_zero _,field,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩⟩

private theorem padding {d : Destination} {v : Value} (after : m.blocks.size + 1 ≤ j)
    (before : j < m.blocks.size + 3) :
    (d.published m v 2).blocks[j]? = some none := by
  let start : Memory := ⟨(m.blocks.setIfInBounds d.root
    (some ((d.site m).header .live))).push (some (OneField.member d.root 0 (.ptr d.pointee) v)),
    d.registered :: d.outer⟩
  have step := Changes.holes start 2 (fun _ => False)
  exact step.retired _ (by simpa [start] using after)
    (by rw [step.size]; simpa [start] using before)

theorem retired (lo : m.blocks.size ≤ j) (hi : j < (r.done m f).blocks.size)
    (notSrc : ¬(r.source m).ownsBlock j) (notDst : ¬(r.receiver m).ownsBlock j)
    (notValue : j ≠ m.blocks.size + 1) : (r.done m f).blocks[j]? = some none := by
  simp only [Unique.Site.ownsBlock,source,receiver] at notSrc notDst
  rw [size] at hi
  by_cases old : j < m.blocks.size + 5
  · rw [sameRight old]
    exact padding (by rw [initSize]; omega) (by rw [initSize]; omega)
  · exact padding (by rw [waitingSize]; omega) (by rw [waitingSize]; omega)

theorem scopes (r : Shape) (m : Memory) (f : String) :
    (r.done m f).scopes =
      Owner.Client.scope Owner.Provider.names (r.source m) (r.receiver m) :: m.scopes := by
  simp [done,Destination.published,secondDest,firstDest,obj,Destination.registered,Memory.schedule,
    Destination.named,Destination.loc,Owner.Client.scope,source,receiver,Unique.Site.loc]
  refine ⟨rfl,?_⟩
  have neq : (Value.loc ⟨m.blocks.size,0⟩ != Value.loc ⟨m.blocks.size + 5,0⟩) = true := by
    change (!(m.blocks.size == m.blocks.size + 5 && (0 : Nat) == 0)) = true
    simp
  rw [List.filter_cons,ite_eq_left neq]
  rfl

theorem started (different : r.left ≠ r.right) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) :
    InvokeCases.Region.Entered Owner.Provider.names (Owner.Move.view f) m (r.done m f)
      (r.source m) (r.receiver m) (m.blocks.size + 1) declarations := by
  refine ⟨?_,?_,(sourceReady nz rt).support,(receiverReady rt).support,scopes r m f,size r m f,
    fun _ h => prior h,fun _ => retired⟩
  · simp [Owner.Client.localAt,Memory.lookup,scopes,Owner.Client.scope,source,receiver,
      List.lookup,beq_eq_false_iff_ne.mpr different]
    rfl
  · simp [Owner.Client.localAt,Memory.lookup,scopes,Owner.Client.scope,receiver,List.lookup]
    rfl

end DerivedPair.Shape
