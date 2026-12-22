import BlocksInstall

/-! The last read of the accumulator in BA uses the same declaration map
and shift theorem as the increment. The original execution proof is for A.
Only the caller and the binding check refer to the executable. -/
noncomputable section
namespace ShiftedGetter
open Theseus Logic Logic.Indexed Framework Framework.Transport Library
open Combined Combined.Install
open ShiftTest (a)
open TransportSource (viewA)
open Accumulator (getDef valueDef cls)
open Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Accumulator.Site} {n : Int} {dst : Program}

/-- The receiver slot is the sole charge. The read preserves ownership. -/
theorem localGet (γ : GName) (i : Info) (vs : Stack) (h : Accumulator.Ready m s n)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Transport.Local γ Pair.a [.invoke i getDef.key [0]] (.ptr s.loc :: vs) m
      (Accumulator.own γ s n) vs (.value (.num n)) (Method.padded m 1)
      [] (Accumulator.own γ s n) 1 := by
  refine ⟨.value _,Accumulator.get i vs [] h (fun _ _ => rfl) room,?_,Method.padded_size⟩
  iintro ⟨W,A⟩
  imodintro
  iframe A
  iapply heap.transport (out := Method.padded m 1) _ h.direct.runtime $$ W
  intro j block hb
  exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb

/-- Check the whole source region up to the live cut, without using
the operation proof for either program. -/
theorem enters (old new : String) (h : Accumulator.Ready m s n) (room : m.blocks.size + 1 ≤ 2^31)
    (i : Info) (k : Code) (vs : Stack) :
    ∀ t ∈ CoreLife.outgoing Pair.a (.live [.invoke i getDef.key [0]] (.ptr s.loc :: vs) m),
      Region ⟨cls,old,new⟩ Pair.a dst k t := by
  have first := Method.invoke_eq (arg := .none) (cls := cls) (i := i) (vs := vs)
    (code := getDef.fn.body) (result := .int) (barrier := true)
    (args := .ptr s.loc :: vs) (order := [0]) (k := []) rfl getDef.found rfl
    h.direct.runtime room trivial h.direct.mostDerived (h.direct.checkCall (.inl rfl))
    h.direct.recordName rfl
  rw [first]
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  apply Region.seq
  apply Region.block
  apply Region.ret
  refine Region.Reads.cast (Region.Reads.field (f := ⟨valueDef.field.id,false,some s.field,0⟩)
    h.direct rfl rfl) ((Method.slot h.slot).load (by simp)) _ _ ?_
  apply Region.jump (out := [.leave,.jump .ret,.endCall getDef.key .int,.barrier]) rfl rfl
  apply Region.leave rfl
  apply Region.jump (out := [.leave,.barrier]) rfl rfl
  have none : (Method.frame cls s.loc .none m).actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,Method.frame,Method.scope,empty]
  exact .leave none (.barrier .cut)

def relocated (target : Stmt) : Transport.Method :=
  ⟨Binding.read Pair.a getDef.key,getDef.fn.result,getDef.fn.body,target,valueDef.layout.record⟩

def getter := relocated getBA.fn.body

theorem mapped : a.Checked Pair.a Pair.ba getter 0 2 1 7 :=
  Blocks.checked.right.embeddings.2.method (l := 0) (j := 2) (s := a) (d := getter)
    (Binding.fresh _ _) rfl rfl rfl rfl rfl rfl rfl rfl ⟨.int,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl

theorem linked : a.Checked Pair.a Pair.clientBA getter 0 2 1 7 :=
  mapped.link Native.baChecked.link

/-- The target program, target body and two identifiers are arbitrary.
    The real dispatch and field layout are premises of the rule. -/
theorem exactGet {old new : String} {target : Stmt}
    (move : Realization (Shift.action ⟨cls,old,new⟩) Pair.a dst (relocated target))
    (γ : GName) (i : Info) (vs : Stack) (k : Code) (h : Accumulator.Ready m s n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    let act := Shift.action ⟨cls,old,new⟩
    Rule γ dst (.live (.invoke i getDef.key [0] :: k) (.ptr s.loc :: vs) (act.memory m))
      (act.memory m) (Accumulator.own γ s n) k vs
      (exactPost (act.memory m) (.value (.num n)) (act.memory (Method.padded m 1))
        [] (Accumulator.own γ s n) 1) :=
  Transport.method (localGet γ i vs h room) move (.invoke i vs rfl ordinary)
    rfl h.direct rfl room (enters old new h room i k vs) Region.closed Region.embeds

/-- Pull back arbitrary supported target memory and discharge the unchanged
observer contract. No writes, extra history, or loss of the receiver. -/
theorem observer (move : a.Checked Pair.a dst getter 0 2 1 7) :
    Accumulator.Get dst getBA.key viewA := by
  intro γ m s n i k vs sup range ordinary room
  have old := inverseA sup
  have lookup := old.read (γ := γ) (n := n)
  rw [Action.heap_eq] at lookup
  apply Rule.inspect lookup
  intro ready
  have path := exactGet (old := a.old) (new := a.new) move.toRealization γ i vs k ready ordinary (by rw [Action.size]; exact room)
  dsimp only at path
  rw [show (⟨cls,a.old,a.new⟩ : Shift) = a from rfl,a.involution] at path
  refine Rule.consequence path (by iintro H; iexact H) ?_
  intro e out word
  dsimp only [exactPost,Accumulator.result,viewA,Accumulator.concrete]
  iintro ⟨%result,A⟩
  iframe A
  ipureintro
  rcases result with ⟨rfl,rfl,rfl,_⟩
  have kept := Changes.holes (a.action.memory m) 1 (fun _ => False)
  have unchanged := TransportSource.changes a.action kept
  rw [a.involution] at unchanged
  exact ⟨rfl,rfl,range,TransportSource.supportA (old.preserve kept id),unchanged⟩

theorem shiftedGet : Accumulator.Get Pair.clientBA Native.ba.a.get viewA :=
  observer linked

theorem shiftedSpec :
    Accumulator.Spec Pair.clientBA Native.ba.a.advance Native.ba.a.get viewA :=
  ⟨Blocks.step,shiftedGet⟩

theorem complete : Owner.Client.Complete Pair.clientBA 7 19 (history Native.ba.b) :=
  Native.clientBA shiftedSpec lifeBA stableBA zeroBA runtimeBA Owner.Native.combinedBA.ops
    (active _) destroyBA declareBA

theorem verified : VerifiedMain Pair.clientBA (· = 7) (fun _ => False) := complete.verified

#print axioms localGet
#print axioms enters
#print axioms mapped
#print axioms linked
#print axioms exactGet
#print axioms observer
#print axioms shiftedGet
#print axioms shiftedSpec
#print axioms complete
#print axioms verified
end ShiftedGetter
