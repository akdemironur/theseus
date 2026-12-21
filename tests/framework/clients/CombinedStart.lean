import CombinedMethods

/-! Allocate both inner locals above an arbitrary caller. The dynamic
integer is installed after reservation of the first object. Each
constructor publishes exactly one member and retires two more slots. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Unique.Caller (allocate null)

def obj (m : Memory) (f id : String) (root : Nat) (sc : Scope) : Destination :=
  ⟨OwnerDestroy.dropB.owner,id,f,OwnerDestroy.dropB.call.key,.int,root,sc,m.scopes⟩

def left (m : Memory) (f : String) := obj m f "d38" m.blocks.size {}
def right (m : Memory) (f : String) :=
  obj m f "d39" (m.blocks.size+5) (left m f).registered

def reserve (m : Memory) (d : Destination) : Memory :=
  ⟨m.blocks.push (some d.reserved),d.named :: d.outer⟩

def reserved (m : Memory) (f : String) := reserve m (left m f)
def init (m : Memory) (f : String) := Dynamic.install (reserved m f) (Dynamic.scalar 17)
def built (m : Memory) (f : String) :=
  (left m f).published (init m f) (.ptr ⟨m.blocks.size+1,0⟩) 2
def waiting (m : Memory) (f : String) := reserve (built m f) (right m f)
def done (m : Memory) (f : String) :=
  (right m f).published (waiting m f) (.ptr .null) 2

structure Select (p : Program) (f id : String) : Prop where
  ctor : ∀ m name j sc x,
    (obj m f name j sc).Constructor p OwnerReset.adopt.key (.pointer id x)
      (OwnerReset.Source.read "8:51" id)

theorem selectedAB : Select Pair.clientAB Owner.Native.abIds.field "d32" := by
  refine ⟨fun m name j sc x => ?_⟩
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,by decide,by change "d32" ≠ "this"; decide,fun _ _ _ => rfl⟩
  change Memory.layout Pair.clientAB.records (Pair.clientAB.records.length+1)
    Owner.Native.abIds.layout.fields = _
  rfl

theorem selectedBA : Select Pair.clientBA Owner.Move.localIds.field "d0" := by
  refine ⟨fun m name j sc x => ?_⟩
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,by decide,by change "d0" ≠ "this"; decide,fun _ _ _ => rfl⟩
  change Memory.layout Pair.clientBA.records (Pair.clientBA.records.length+1)
    OwnerDestroy.dropB.record.fields = _
  rfl

variable {m mid out : Memory} {p : Program} {f id : String}
  {k : Code} {vs : Stack}

theorem construct {input : Memory} {name loc : String} {n : Nat} {sc : Scope}
    {arg : Expr} {x : Addr} (sel : Select p f id)
    (start : input.reserveLocal (obj m f name n sc).binding =
      .ok (mid,(obj m f name n sc).loc))
    (eval : Eval p arg mid (.ptr x) out)
    (pending : (obj m f name n sc).Reserved out)
    (room : out.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec (make OwnerReset.adopt.key name loc arg) :: k) vs input)
      (.live k vs ((obj m f name n sc).published out (.ptr x) 2)) := by
  let d := obj m f name n sc
  let i := Info.mk Owner.Client.ty .prvalue (pos loc)
  let rest := Instr.initLocal i d.binding d.loc :: k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i OwnerReset.adopt.key [arg]) :: rest) vs mid)
    ?_ rfl ?_
  · change [startLocal d.binding (.construct i OwnerReset.adopt.key [arg]) k vs input] = _
    simp only [startLocal,d,start]
    rfl
  have invoke : To p (.live (.eval (.construct i OwnerReset.adopt.key [arg]) :: rest) vs mid)
      (.live (.construct i OwnerReset.adopt.key [0] :: rest) (.ptr x :: vs) out) := by
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro u step
    cases step with
    | construct => exact eval _ _
    | ctorOrder _ _ order =>
      have mem := mem_permutations_iff.mpr order
      change _ ∈ [[(arg,0)]] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact eval _ _
  exact invoke.trans (Destination.build (.pointer id x) out x 0 pending
    (sel.ctor _ _ _ _ _) rfl rfl trivial (by simp [Method.Arg.cost]; omega)
    (.inl rfl) pending (Destination.pointerInput pending))

theorem builtSize (m : Memory) (f : String) : (built m f).blocks.size = m.blocks.size + 5 := by
  simp [built,Destination.publishedSize,init,Dynamic.install,reserved,reserve]

theorem size (m : Memory) (f : String) : (done m f).blocks.size = m.blocks.size + 9 := by
  simp [done,Destination.publishedSize,waiting,reserve,builtSize]

theorem leftReserved (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    (left m f).Reserved (init m f) := by
  refine ⟨nz,rfl,?_,rt⟩
  simp [init,Dynamic.install,reserved,reserve,left,obj,Array.getElem?_push]

theorem rightReserved (rt : m.constantFloor = none) : (right m f).Reserved (waiting m f) := by
  refine ⟨Nat.succ_ne_zero _,rfl,?_,rt⟩
  simp only [waiting,reserve,right,obj,Array.getElem?_push,builtSize,↓reduceIte]

theorem run (sel : Select p f id) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size + 9 ≤ 2^31) :
    To p (.live (.exec (first OwnerReset.adopt.key) :: .exec (second OwnerReset.adopt.key) :: k)
        vs m.enter) (.live k vs (done m f)) := by
  refine Segment.trans (v := []) (w := []) (t := .live (.exec (second OwnerReset.adopt.key) :: k) vs (built m f)) ?_ ?_
  · refine construct (m := m) (n := m.blocks.size) (sc := {}) (mid := reserved m f)
      (out := init m f) (x := ⟨m.blocks.size+1,0⟩) sel ?_ ?_ (leftReserved nz rt) ?_
    · have limit : ¬2147483648 ≤ m.blocks.size := by omega
      simp [Memory.reserveLocal,Memory.reserve,Memory.enter,limit]
      rfl
    · rw [show (⟨m.blocks.size+1,0⟩ : Addr) = Dynamic.addr (reserved m f) by
        simp only [Dynamic.addr,reserved,reserve,Array.size_push]]
      refine Dynamic.new_scalar (m := reserved m f) (x := 17)
        (i := Unique.Caller.info (.ptr .int) (pos "7:22"))
        (e := Unique.Caller.lit (pos "7:30") 17) rfl Eval.lit ?_
      simp only [reserved,reserve,Array.size_push]
      omega
    · simp only [init,Dynamic.install,reserved,reserve,Array.size_push]
      omega
  · refine construct (m := m) (n := m.blocks.size+5) (sc := (left m f).registered)
      (mid := waiting m f) (out := waiting m f) (x := .null) sel ?_
      Unique.Caller.eval_null (rightReserved rt) ?_
    · have limit : ¬2147483648 ≤ m.blocks.size+5 := by omega
      simp [Memory.reserveLocal,Memory.reserve,builtSize,limit]
      rfl
    · simp only [waiting,reserve,Array.size_push,builtSize]
      omega

end Combined.Install
