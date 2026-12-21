import OwnerBindings
import OwnerLifetime
import Theseus.Logic.CheckedBatch

/-! Actual OwnerCell constructors, method linkage, and acquisition of the
    checked inventory at the scope containing the client statements. -/
noncomputable section
namespace Owner.Install
open Theseus Theseus.Framework Theseus.Logic Theseus.Library Theseus.Logic.Indexed
open Iris Iris.BI Owner.Client Owner.Provider Owner.Native OwnerDestroy
open OwnerReset
local bi (IProp CppGF)

variable {p : Program} {m mid out : Memory} {s d : Unique.Site}
  {k : Code} {vs : Stack} {γ : GName}

theorem active : Client.Active concrete := by
  constructor
  · intro m s q sup
    exact ⟨_,(toOld sup).header,rfl⟩
  · intro m s d q r i x y ne own
    change Move.Support Move.localIds.field m s q at x
    change Move.Support Move.localIds.field m d r at y
    rintro (other|rfl)
    · exact x.disjoint y ne own other
    · exact x.outside y.target own
  · intro m s q h
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt (toOld h).before)

def selectedTransfer : Source.Selected Pair.clientTransferB Source.rest :=
  ⟨Pair.clientTransferB_declarations,OwnerReset.reset.link transfer.link,
    adopt.link transfer.link,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def selectedRecover : Source.Selected Pair.clientRecoverB Source.rest :=
  ⟨Pair.clientRecoverB_declarations,OwnerReset.reset.link recover.link,
    adopt.link recover.link,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem methods (installed : Installed Pair.b p Move.localIds)
    (src : Source.Selected p Source.rest) (dtor : dropB.In p 0 1) :
    Use p names concrete :=
  ⟨installed.ops,active,resetIn src dtor,destroyIn dtor⟩

theorem transferOps : Use Pair.clientTransferB names concrete :=
  methods transfer selectedTransfer ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

theorem recoverOps : Use Pair.clientRecoverB names concrete :=
  methods recover selectedRecover ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

def dest (id : String) (root : Nat) (scope : Scope) : Destination :=
  ⟨dropB.owner,id,ptrB.field.id,dropB.call.key,.int,root,scope,[{}]⟩

def stmt (dest : Destination) (pos : String) (arg : Expr) :=
  Stmt.seq [.decl dest.binding (.construct ⟨Client.ty,.prvalue,pos⟩ adopt.key [arg])]

theorem declare (src : Source.Selected p Source.rest)
    {id : String} {n : Nat} {sc : Scope} {arg : Expr} {x : Addr}
    (pos : String) (reserved : m.reserveLocal (dest id n sc).binding =
      .ok (mid,(dest id n sc).loc))
    (eval : Eval p arg mid (.ptr x) out) (pending : (dest id n sc).Reserved out)
    (room : out.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec (stmt (dest id n sc) pos arg) :: k) vs m)
      (.live k vs ((dest id n sc).published out (.ptr x) 2)) := by
  let d := dest id n sc
  let i := Info.mk Client.ty .prvalue pos
  let rest := Instr.initLocal i d.binding d.loc :: k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i adopt.key [arg]) :: rest) vs mid) ?_ rfl ?_
  · change [startLocal d.binding (.construct i adopt.key [arg]) k vs m] = _
    simp only [startLocal,d,reserved]
    rfl
  have start : To p (.live (.eval (.construct i adopt.key [arg]) :: rest) vs mid)
      (.live (.construct i adopt.key [0] :: rest) (.ptr x :: vs) out) := by
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro u step
    cases step with
    | construct => exact eval _ _
    | ctorOrder _ _ order =>
      have mem := mem_permutations_iff.mpr order
      change _ ∈ [[(arg,0)]] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact eval _ _
  have ctor : d.Constructor p adopt.key (.pointer "d0" x) (Source.read "8:51" "d0") :=
    ⟨src.lookupCtor,by
        change p.records.find? (·.name == dropB.owner) = some dropB.record
        rw [← List.head?_filter,src.layout]; rfl,
      by change Memory.layout p.records (p.records.length+1) dropB.record.fields = _; rfl,
      rfl,rfl,rfl,by decide,by change "d0" ≠ "this"; decide,fun _ _ _ => rfl⟩
  exact start.trans (Destination.build (.pointer "d0" x) out x 0 pending ctor rfl rfl trivial
    (by simp [Method.Arg.cost]; omega) (.inl rfl) pending (Destination.pointerInput pending))

def a := dest "d5" 1 {}
def b := dest "d6" 6 a.registered
def reserve (m : Memory) (d : Destination) : Memory :=
  ⟨m.blocks.push (some d.reserved),d.named :: d.outer⟩
def first := reserve {} a
def init (x : Int) := Dynamic.install first (Dynamic.scalar x)
def built (x : Int) := a.published (init x) (.ptr ⟨2,0⟩) 2
def second (x : Int) := reserve (built x) b
def single := b.published (second 12) (.ptr .null) 2
def bothArg := Dynamic.install (second 15) (Dynamic.scalar 7)
def both := b.published bothArg (.ptr ⟨7,0⟩) 2

theorem issue {x y : Unique.Holding}
    (uniq : ((resources s x ++ resources d y).map Prod.fst).Nodup)
    (check : (checkBatch m (resources s x ++ resources d y)).isSome) :
    heap γ {} ⊢ |==> (heap γ m ∗ concrete.own γ s x ∗ concrete.own γ d y) := by
  iintro W
  imod issue_checked uniq check $$ W with ⟨W,T⟩
  imodintro
  iframe W
  dsimp only [concrete,Move.view]
  iapply (tickets.append _ _).1 $$ T

open Unique.Caller (allocate null)

theorem initialOwner (src : Source.Selected p Source.rest) (base : String) (x : Int)
    (lit : Eval p (Unique.Caller.lit (file base "4:28") x) first (.num x) first) :
    To p (.live (.exec (stmt a (file base "4:13")
      (allocate (file base "4:20") (file base "4:28") x)) :: k) vs ({} : Memory).enter)
      (.live k vs (built x)) :=
  declare (id := "d5") (n := 1) (sc := {}) (mid := first) (out := init x)
    (x := ⟨2,0⟩) src _ rfl
    (Dynamic.new_scalar rfl lit (by change 2 < 2^31; decide))
    ⟨by decide,rfl,rfl,rfl⟩ (by change 3+3 ≤ 2^31; decide)

theorem emptyReceiver :
    To Pair.clientTransferB (.live (.exec (stmt b (file "transfer" "5:13")
      (null (file "transfer" "5:22"))) :: k) vs (built 12))
      (.live k vs single) :=
  declare (id := "d6") (n := 6) (sc := a.registered) (mid := second 12)
    (out := second 12) (x := .null) selectedTransfer _ rfl Unique.Caller.eval_null
    ⟨by decide,rfl,rfl,rfl⟩ (by change 7+3 ≤ 2^31; decide)

theorem fullReceiver :
    To Pair.clientRecoverB (.live (.exec (stmt b (file "recover" "5:13")
      (allocate (file "recover" "5:22") (file "recover" "5:30") 7)) :: k) vs (built 15))
      (.live k vs both) :=
  declare (id := "d6") (n := 6) (sc := a.registered) (mid := second 15)
    (out := bothArg) (x := ⟨7,0⟩) selectedRecover _ rfl
    (Dynamic.new_scalar rfl Eval.lit (by change 7 < 2^31; decide))
    ⟨by decide,rfl,rfl,rfl⟩ (by change 8+3 ≤ 2^31; decide)

def src := left 1 3
def dst := right 6 7
def occupied := right 6 8

theorem singlePath :
    To Pair.clientTransferB (initial Pair.clientTransferB)
      (.live (plan.code names src.id dst.id tail) [] single) := by
  let after := plan.code names src.id dst.id tail
  let initB := stmt b (file "transfer" "5:13") (null (file "transfer" "5:22"))
  let initA := stmt a (file "transfer" "4:13")
    (allocate (file "transfer" "4:20") (file "transfer" "4:28") 12)
  have path : To Pair.clientTransferB (initial Pair.clientTransferB)
      (.live (.exec initA :: .exec initB :: after) [] ({} : Memory).enter) :=
    Segment.one rfl rfl
  exact path.trans ((initialOwner selectedTransfer "transfer" 12 Eval.lit).trans emptyReceiver)

theorem bothPath :
    To Pair.clientRecoverB (initial Pair.clientRecoverB)
      (.live (rest recoverMain.fn tail) [] both) := by
  let initB := stmt b (file "recover" "5:13")
    (allocate (file "recover" "5:22") (file "recover" "5:30") 7)
  let initA := stmt a (file "recover" "4:13")
    (allocate (file "recover" "4:20") (file "recover" "4:28") 15)
  have path : To Pair.clientRecoverB (initial Pair.clientRecoverB)
      (.live (.exec initA :: .exec initB :: rest recoverMain.fn tail) [] ({} : Memory).enter) :=
    Segment.one rfl rfl
  exact path.trans ((initialOwner selectedRecover "recover" 15 Eval.lit).trans fullReceiver)

theorem singleStart :
    Start Pair.clientTransferB names concrete src dst single 2 12 none
      (plan.code names src.id dst.id tail) := by
  refine ⟨⟨[.exec transferMain.fn.body,.endCall "main" .int],[],rfl⟩,singlePath,
    fun _ => issue (by decide) rfl,by decide,rfl,rfl,?_,?_,rfl,rfl,?_⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨2,0⟩,rfl⟩,
      Dynamic.scalar 12,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr .null,rfl⟩,trivial⟩
  · intro i b alive
    have lt := (Array.getElem?_eq_some_iff.mp alive).choose
    change i < 10 at lt
    have legal : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 := by
      apply Classical.byContradiction
      intro no
      have h : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl <;> cases alive
    simp only [Unique.Site.ownsBlock,src,dst,left,right]
    omega

theorem bothStart :
    Start Pair.clientRecoverB names concrete src occupied both 2 15 (some (7,7))
      (rest recoverMain.fn tail) := by
  refine ⟨⟨[.exec recoverMain.fn.body,.endCall "main" .int],[],rfl⟩,bothPath,
    fun _ => issue (by decide) rfl,by decide,rfl,rfl,?_,?_,rfl,rfl,?_⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨2,0⟩,rfl⟩,
      Dynamic.scalar 15,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact fromOld ⟨by decide,by decide,rfl,⟨.ptr ⟨7,0⟩,rfl⟩,
      Dynamic.scalar 7,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro i b alive
    have lt := (Array.getElem?_eq_some_iff.mp alive).choose
    change i < 11 at lt
    have legal : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      apply Classical.byContradiction
      intro no
      have h : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl <;> cases alive
    simp only [Unique.Site.ownsBlock,src,occupied,left,right,Unique.targetOf,
      Option.map_some,Option.some.injEq]
    omega

theorem transferred :
    Complete Pair.clientTransferB 12 15 (disposed names src dst) :=
  Client.transferMain transferOps plan rfl singleStart (by change 10+5 ≤ 2^31; decide)

theorem transferVerified : VerifiedMain Pair.clientTransferB (· = 12) (fun _ => False) :=
  transferred.verified

#print axioms transferOps
#print axioms recoverOps
#print axioms declare
#print axioms singleStart
#print axioms bothStart
#print axioms transferred
#print axioms transferVerified

end Owner.Install
