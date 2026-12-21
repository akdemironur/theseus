import DerivedShape
import OwnerProvider

/-! Allocate both inner locals above an arbitrary caller. The dynamic
integer is installed after reservation of the first object. Each
constructor publishes exactly one member and retires two more slots. -/
noncomputable section
namespace DerivedPair.Shape
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Unique.Caller (allocate null)

def obj (m : Memory) (f id : String) (root : Nat) (sc : Scope) : Destination :=
  ⟨OwnerDestroy.dropB.owner,id,f,OwnerDestroy.dropB.call.key,.int,root,sc,m.scopes⟩

variable (r : Shape)

def firstDest (m : Memory) (f : String) := obj m f r.left m.blocks.size {}
def secondDest (m : Memory) (f : String) :=
  obj m f r.right (m.blocks.size+5) (r.firstDest m f).registered

def reserve (m : Memory) (d : Destination) : Memory :=
  ⟨m.blocks.push (some d.reserved),d.named :: d.outer⟩

def reserved (m : Memory) (f : String) := reserve m (r.firstDest m f)
def init (m : Memory) (f : String) := Dynamic.install (r.reserved m f) (Dynamic.scalar r.payload)
def built (m : Memory) (f : String) :=
  (r.firstDest m f).published (r.init m f) (.ptr ⟨m.blocks.size+1,0⟩) 2
def waiting (m : Memory) (f : String) := reserve (r.built m f) (r.secondDest m f)
def done (m : Memory) (f : String) :=
  (r.secondDest m f).published (r.waiting m f) (.ptr .null) 2

/-- The formal and the two expression annotations come from the selected
    constructor. It is the whole Constructor law that admits a binding. -/
structure Input where
  key : String
  id : String
  read : Info
  ref : Info

structure Select (p : Program) (f : String) (q : Input) : Prop where
  ctor : ∀ m name j sc x,
    (obj m f name j sc).Constructor p q.key (.pointer q.id x)
      (.cast q.read "LValueToRValue" (.var q.ref q.id))

variable {r} {m mid out : Memory} {p : Program} {f : String} {q : Input}
  {k : Code} {vs : Stack}

theorem construct {input : Memory} {name loc : String} {n : Nat} {sc : Scope}
    {arg : Expr} {x : Addr} (sel : Select p f q)
    (start : input.reserveLocal (obj m f name n sc).binding =
      .ok (mid,(obj m f name n sc).loc))
    (eval : Eval p arg mid (.ptr x) out)
    (pending : (obj m f name n sc).Reserved out)
    (room : out.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec (.seq [.decl (obj m f name n sc).binding
      (.construct ⟨Owner.Client.ty,.prvalue,loc⟩ q.key [arg])]) :: k) vs input)
      (.live k vs ((obj m f name n sc).published out (.ptr x) 2)) := by
  let d := obj m f name n sc
  let i := Info.mk Owner.Client.ty .prvalue loc
  let rest := Instr.initLocal i d.binding d.loc :: k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i q.key [arg]) :: rest) vs mid)
    ?_ rfl ?_
  · change [startLocal d.binding (.construct i q.key [arg]) k vs input] = _
    simp only [startLocal,d,start]
    rfl
  have invoke : To p (.live (.eval (.construct i q.key [arg]) :: rest) vs mid)
      (.live (.construct i q.key [0] :: rest) (.ptr x :: vs) out) := by
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro u step
    cases step with
    | construct => exact eval _ _
    | ctorOrder _ _ order =>
      have mem := mem_permutations_iff.mpr order
      change _ ∈ [[(arg,0)]] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact eval _ _
  exact invoke.trans (Destination.build (.pointer q.id x) out x 0 pending
    (sel.ctor _ _ _ _ _) rfl rfl trivial (by simp [Method.Arg.cost]; omega)
    (.inl rfl) pending (Destination.pointerInput pending))

theorem builtSize (r : Shape) (m : Memory) (f : String) : (r.built m f).blocks.size = m.blocks.size + 5 := by
  simp [built,Destination.publishedSize,init,Dynamic.install,reserved,reserve]

theorem size (r : Shape) (m : Memory) (f : String) : (r.done m f).blocks.size = m.blocks.size + 9 := by
  simp [done,Destination.publishedSize,waiting,reserve,builtSize]

theorem leftReserved (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    (r.firstDest m f).Reserved (r.init m f) := by
  refine ⟨nz,rfl,?_,rt⟩
  simp [init,Dynamic.install,reserved,reserve,firstDest,obj,Array.getElem?_push]

theorem rightReserved (rt : m.constantFloor = none) : (r.secondDest m f).Reserved (r.waiting m f) := by
  refine ⟨Nat.succ_ne_zero _,rfl,?_,rt⟩
  simp only [waiting,reserve,secondDest,obj,Array.getElem?_push,builtSize,↓reduceIte]

theorem run (r : Shape) (fit : Fits r.payload) (sel : Select p f q) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size + 9 ≤ 2^31) :
    To p (.live (.exec (r.first q.key) :: .exec (r.second q.key) :: k)
        vs m.enter) (.live k vs (r.done m f)) := by
  refine Segment.trans (v := []) (w := []) (t := .live (.exec (r.second q.key) :: k) vs (r.built m f)) ?_ ?_
  · refine construct (m := m) (n := m.blocks.size) (name := r.left) (loc := r.leftLoc)
      (arg := allocate r.allocLoc r.valueLoc r.payload) (sc := {}) (mid := r.reserved m f)
      (out := r.init m f) (x := ⟨m.blocks.size+1,0⟩) sel ?_ ?_ (leftReserved nz rt) ?_
    · have limit : ¬2147483648 ≤ m.blocks.size := by omega
      simp [Memory.reserveLocal,Memory.reserve,Memory.enter,limit]
      rfl
    · rw [show (⟨m.blocks.size+1,0⟩ : Addr) = Dynamic.addr (r.reserved m f) by
        simp only [Dynamic.addr,reserved,reserve,Array.size_push]]
      refine Dynamic.new_scalar (m := r.reserved m f) (x := r.payload)
        (i := Unique.Caller.info (.ptr .int) r.allocLoc)
        (e := Unique.Caller.lit r.valueLoc r.payload) rfl ?_ ?_
      · rw [← Automatic.Site.literal_int r.valueLoc fit]
        exact .lit
      simp only [reserved,reserve,Array.size_push]
      omega
    · simp only [init,Dynamic.install,reserved,reserve,Array.size_push]
      omega
  · refine construct (m := m) (n := m.blocks.size+5) (name := r.right) (loc := r.rightLoc)
      (arg := null r.nullLoc) (sc := (r.firstDest m f).registered)
      (mid := r.waiting m f) (out := r.waiting m f) (x := .null) sel ?_
      Unique.Caller.eval_null (rightReserved rt) ?_
    · have limit : ¬2147483648 ≤ m.blocks.size+5 := by omega
      simp [Memory.reserveLocal,Memory.reserve,builtSize,limit]
      rfl
    · simp only [waiting,reserve,Array.size_push,builtSize]
      omega

end DerivedPair.Shape
