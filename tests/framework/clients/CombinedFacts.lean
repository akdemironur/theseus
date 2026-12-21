import CombinedStart

/-! The inner scope owns precisely the two new receivers, their members
and a fresh dynamic integer. The outer scope and its live blocks can
be arbitrary. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

variable {m : Memory} {f : String} {j : Nat}

theorem initSize (m : Memory) (f : String) : (init m f).blocks.size = m.blocks.size+2 := by
  simp [init,Dynamic.install,reserved,reserve]

theorem waitingSize (m : Memory) (f : String) :
    (waiting m f).blocks.size = m.blocks.size+6 := by
  simp [waiting,reserve,builtSize]

theorem sameLeft (prior : j < m.blocks.size) :
    (built m f).blocks[j]? = m.blocks[j]? := by
  unfold built
  rw [Destination.other _ (by rw [initSize]; omega) (Nat.ne_of_lt prior)]
  have next : j ≠ m.blocks.size+1 := by omega
  simp only [init,Dynamic.install,reserved,reserve,Array.getElem?_push,
    Array.size_push,next,Nat.ne_of_lt prior,↓reduceIte]

theorem sameRight (prior : j < m.blocks.size+5) :
    (done m f).blocks[j]? = (built m f).blocks[j]? := by
  unfold done
  rw [Destination.other _ (by rw [waitingSize]; omega) (Nat.ne_of_lt prior)]
  simp only [waiting,reserve,Array.getElem?_push,builtSize,Nat.ne_of_lt prior,↓reduceIte]

theorem prior (before : j < m.blocks.size) :
    (done m f).blocks[j]? = m.blocks[j]? :=
  (sameRight (by omega)).trans (sameLeft before)

theorem runtime (rt : m.constantFloor = none) : (done m f).constantFloor = none :=
  (rightReserved rt).publishedRuntime _ _

theorem payload (rt : m.constantFloor = none) :
    Slot (done m f) ⟨m.blocks.size+1,0⟩ (Dynamic.scalar 17) 0 .int .live (.num 17) := by
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  change (done m f).blocks[m.blocks.size+1]? = _
  rw [sameRight (by omega),built,Destination.other _ (by rw [initSize]; omega)
    (show m.blocks.size+1 ≠ m.blocks.size by omega)]
  simp only [init,Dynamic.install,reserved,reserve,Array.getElem?_push,Array.size_push,↓reduceIte]

theorem sourceReady (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    Owner.Move.Ready f (done m f) (src m) (some (m.blocks.size+1)) := by
  let v := Value.ptr ⟨m.blocks.size+1,0⟩
  have header := (leftReserved (f := f) nz rt).publishedHeader v 2
  have field := (left m f).publishedField (init m f) v 2
  rw [initSize] at field
  simp only [Destination.site,initSize] at header
  have head : (done m f).blocks[(src m).root]? =
      some (some ((Owner.Move.site f (src m)).header .live)) :=
    (sameRight (by change m.blocks.size < m.blocks.size+5; omega)).trans header
  have mem : (done m f).blocks[(src m).member]? = some (some ((src m).block v)) :=
    (sameRight (by change m.blocks.size+2 < m.blocks.size+5; omega)).trans field
  refine ⟨⟨nz,by simp [src],head,⟨_,mem⟩,?_⟩,
    ⟨Nat.succ_ne_zero _,mem,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩⟩
  exact ⟨Dynamic.scalar 17,⟨Nat.succ_ne_zero _,(payload (f := f) rt).present,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem receiverReady (rt : m.constantFloor = none) :
    Owner.Move.Ready f (done m f) (dst m) none := by
  have header := (rightReserved (f := f) rt).publishedHeader (.ptr .null) 2
  have field := (right m f).publishedField (waiting m f) (.ptr .null) 2
  rw [waitingSize] at field
  simp only [Destination.site,waitingSize] at header
  exact ⟨⟨Nat.succ_ne_zero _,Nat.lt_succ_self _,header,⟨_,field⟩,trivial⟩,
    ⟨Nat.succ_ne_zero _,field,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩⟩

private theorem padding {d : Destination} {v : Value} (after : m.blocks.size+1 ≤ j)
    (before : j < m.blocks.size+3) :
    (d.published m v 2).blocks[j]? = some none := by
  let start : Memory := ⟨(m.blocks.setIfInBounds d.root
    (some ((d.site m).header .live))).push (some (OneField.member d.root 0 (.ptr d.pointee) v)),
    d.registered :: d.outer⟩
  have step := Changes.holes start 2 (fun _ => False)
  exact step.retired _ (by simpa [start] using after)
    (by rw [step.size]; simpa [start] using before)

theorem retired (lo : m.blocks.size ≤ j) (hi : j < (done m f).blocks.size)
    (notSrc : ¬(src m).ownsBlock j) (notDst : ¬(dst m).ownsBlock j)
    (notValue : j ≠ m.blocks.size+1) : (done m f).blocks[j]? = some none := by
  simp only [Unique.Site.ownsBlock,src,dst] at notSrc notDst
  rw [size] at hi
  by_cases left : j < m.blocks.size+5
  · rw [sameRight left]
    exact padding (by rw [initSize]; omega) (by rw [initSize]; omega)
  · exact padding (by rw [waitingSize]; omega) (by rw [waitingSize]; omega)

theorem scopes (m : Memory) (f : String) :
    (done m f).scopes = Owner.Client.scope Owner.Provider.names (src m) (dst m) :: m.scopes := by
  simp [done,Destination.published,right,left,obj,Destination.registered,Memory.schedule,
    Destination.named,Destination.loc,Owner.Client.scope,src,dst,Unique.Site.loc]
  refine ⟨rfl,?_⟩
  have neq : (Value.loc ⟨m.blocks.size,0⟩ != Value.loc ⟨m.blocks.size+5,0⟩) = true := by
    change (!(m.blocks.size == m.blocks.size+5 && (0 : Nat) == 0)) = true
    simp
  rw [List.filter_cons,ite_eq_left neq]
  rfl

theorem started (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    Started Owner.Provider.names (Owner.Move.view f) m (done m f) := by
  refine ⟨?_,?_,(sourceReady nz rt).support,(receiverReady rt).support,scopes m f,size m f,
    fun _ h => prior h,fun _ => retired⟩
  · unfold Owner.Client.localAt
    rw [Memory.lookup,scopes]
    rfl
  · unfold Owner.Client.localAt
    rw [Memory.lookup,scopes]
    rfl

end Combined.Install
