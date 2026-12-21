import CombinedMethods
import AccumulatorLifetime

/-! Realize the outer Accumulator under both header orders. Only the
record field identifier changes. The shifted header is constructed by
the actual declaration and inspected at the caller's implicit leave. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Framework Theseus.Framework.Transport Theseus.Logic Theseus.Logic.Indexed
open Accumulator Accumulator.Client Iris Iris.BI
open ShiftTest (a)
open TransportSource (viewA SupportsA)
local bi (IProp CppGF)

theorem constructAB :
    Exec Pair.clientAB (.seq [total.declare Native.ab.a]) Single.before
      (Single.installed total.id total.start) := by
  cpp_construct

def lifeAB : Lifetime Pair.clientAB Native.ab.a concrete total 4 :=
  Single.lifetime constructAB rfl

theorem zeroAB : lifeAB.installed.blocks[0]? = some none := rfl
theorem runtimeAB : lifeAB.installed.constantFloor = none := rfl

theorem stableAB : Stable concrete := by
  intro m out s live ch
  change Supports m s at live
  obtain ⟨cells,pres⟩ := live.member
  have lt := (Array.getElem?_eq_some_iff.mp live.direct.present).choose
  have lm := (Array.getElem?_eq_some_iff.mp pres).choose
  exact ⟨live.direct.transport (ch.same _ lt id) (ch.runtime live.direct.runtime),
    live.before,cells,(ch.same _ lm id).trans pres⟩

theorem stableBA : Stable viewA := by
  intro m out s live ch
  have old := inverseA live
  have frame := TransportSource.changes a.action ch
  have kept := TransportSource.supportA (stableAB old frame)
  rw [a.involution] at kept
  exact kept

def installedBA := a.action.memory (Single.installed total.id total.start)

theorem constructBA :
    Exec Pair.clientBA (.seq [total.declare Native.ba.a]) Single.before installedBA := by
  cpp_construct

theorem localBA : Local installedBA total.id (Single.site total.id).loc := by
  have old := Single.localBinding (id := total.id) (n := total.start)
  obtain ⟨b,h,lt,arr⟩ := old.standalone
  exact ⟨old.lookup,old.nz,_,Action.present h,lt,arr⟩

variable {γ : GName} {k : Code} {vs : Stack} {n : Int} {spent : Nat}
  {cells : Std.TreeMap Nat Value} {m : Memory}

theorem issueBA :
    Rule γ Pair.clientBA
      (.live (.exec (.seq [total.declare Native.ba.a]) :: k) vs Single.before)
      Single.before iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out = installedBA⌝ ∗
        own γ (Single.site total.id) total.start)) := by
  have unique : ((resources (Single.site total.id) total.start).map Prod.fst).Nodup := by
    change ([ownerKey 1,ownerKey 2,cellKey ⟨2,0⟩] : List Key).Nodup
    decide
  have fresh := issue_checked (γ := γ) (m := Single.installed total.id total.start) unique rfl
  have enter : heap γ Single.before ⊢ heap γ {} :=
    heap.transport (fun _ _ h => h) rfl
  refine Rule.lift (exit := .fall) (out := installedBA) (constructBA k vs) ?_
  unfold installedBA
  rw [Action.heap_eq]
  iintro ⟨W,-⟩
  ihave W := enter $$ W
  imod fresh $$ W with ⟨W,H⟩
  imodintro
  unfold own
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

/-- Destruction reads the shifted header and visits its scalar member.
It spends no new slot and leaves only the prior tombstones. -/
theorem retireBA :
    To Pair.clientBA (.live (.leave :: k) vs
      (a.action.memory (Single.activation total.id cells spent)))
      (.live k vs (a.action.memory {Single.removed total.id spent with scopes := [{}]})) := by
  simp only [Action.memory,Single.activation,Single.removed,List.map_toArray,
    List.map_cons,List.map_replicate,Option.map_none,Option.map_some]
  let s := Single.site total.id
  let m : Memory := ⟨(none :: some (TransportSource.headerA s) ::
    some (s.image cells) :: none :: none :: List.replicate spent none).toArray,
    Single.scopes total.id⟩
  let cur := {m with blocks := m.blocks.setIfInBounds s.root
                                (some {TransportSource.headerA s with phase := .destroying})}
  have scalar : Dispose Pair.clientBA "" (.loc s.field) cur
      (cur.finishDestruction (.loc s.field)) [] := Dispose.leaf rfl rfl rfl
  have dispose : Dispose Pair.clientBA "" (.loc s.loc) m
      (Single.removed total.id spent) [] :=
    Dispose.implicit (mid := cur) (xs := [("",.loc s.field)]) rfl rfl
      (.cons scalar .nil) rfl
  have cleanup : Drain Pair.clientBA [("",.loc s.loc)] m
      (Single.removed total.id spent) [] := .cons dispose .nil
  exact cleanup.leave rfl

theorem leaveBA (support : SupportsA m (Single.site total.id))
    (change : Changes installedBA m spent (fun j => j = (Single.site total.id).member)) :
    Rule γ Pair.clientBA (.live (.leave :: k) vs m) m (own γ (Single.site total.id) n) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out.scopes = [{}] ∧
        out.blocks.size = m.blocks.size ∧ Reclaimed out⌝)) := by
  have moved := TransportSource.changes a.action change
  unfold installedBA at moved
  rw [a.involution] at moved
  obtain ⟨cs,eq⟩ := Single.normalize (inverseA support) moved
  have mem := congrArg a.action.memory eq
  rw [a.involution] at mem
  subst m
  let out := {Single.removed total.id spent with scopes := [{}]}
  have release : heap γ (Single.activation total.id cs spent) ∗ own γ (Single.site total.id) n ⊢
      |==> heap γ out := Batch.retire (fun _ _ v outside => (outside (Single.covered v)).elim)
  refine Rule.lift (exit := .fall) (out := a.action.memory out) retireBA ?_
  rw [Action.heap_eq,Action.heap_eq]
  iintro H
  imod release $$ H with W
  imodintro
  iframe W
  ipureintro
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rw [Action.size,Action.size]
    rfl
  · intro j b found
    obtain ⟨old,prior,_⟩ := Action.origin found
    exact Single.empty (id := total.id) (spent := spent) j old prior

def lifeBA : Lifetime Pair.clientBA Native.ba.a viewA total 4 where
  site := Single.site total.id
  installed := installedBA
  live := TransportSource.supportA Single.live
  binding := localBA
  slots := by unfold installedBA; rw [Action.size]; rfl
  declare := fun _ _ _ _ _ => issueBA
  leave := fun _ _ _ _ _ _ _ _ support change => leaveBA support change

theorem zeroBA : lifeBA.installed.blocks[0]? = some none := by
  change installedBA.blocks[0]? = some none
  simp only [installedBA,Action.memory,Array.getElem?_map]
  rfl
theorem runtimeBA : lifeBA.installed.constantFloor = none := rfl

#print axioms lifeAB
#print axioms lifeBA
#print axioms stableAB
#print axioms stableBA
#print axioms zeroAB
#print axioms zeroBA
#print axioms runtimeAB
#print axioms runtimeBA
end Combined.Install
