import Shift
import ClientAB
import OwnerTransfer
import Theseus.Framework.StackExtension
import Theseus.Library.Unique.Reset

/-! A direct proof against the target destructor. The external statement
    at the end uses the same memory reindexing as the transported cut.
    No source execution is assumed or translated. -/
noncomputable section
namespace DirectB
open Theseus Theseus.Framework Theseus.Framework.Binding
open Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Owner.Move (site Support Ready)
open Iris Iris.BI
local bi (IProp CppGF)

def mapped := ShiftTest.bMapped
def shifted : Destructor :=
  ⟨"OwnerCell",mapped.layout.record,read Pair.ab ShiftTest.bShifted.key,
    ShiftTest.bShifted.fn,rfl,rfl,rfl,rfl⟩

theorem binding : shifted.In Pair.clientAB 3 15 := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

theorem rejectPrefix : ¬ Header.Linked Pair.b Pair.clientAB := by
  intro link
  have same := congrArg (fun rs => rs.head?.map Record.name) link.records
  exact (by decide : Pair.b.records.head?.map Record.name ≠
    (Pair.clientAB.records.take Pair.b.records.length).head?.map Record.name) same

def command := (OwnerDestroy.onlyStmt shifted.fn.body).get (by rfl)

def memberId (f : Func) : Option String := do
  let .expr (.member _ _ id) ← (Occurrence.Node.stmt f.body).atPath [0,0,0,0,0] | none
  return id

theorem positions :
    mapped.slot = 0 ∧ shifted.record.fields = [mapped.field] ∧
    mapped.field.ty = .ptr .int ∧ mapped.field.isRef = false ∧
    memberId shifted.fn = some mapped.field.id ∧
    memberId OwnerDestroy.dropB.fn ≠ memberId shifted.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem rejectOldRead : ¬ Holds Pair.clientAB OwnerDestroy.dropB.call := by
  intro old
  have eq : some OwnerDestroy.dropB.fn = some shifted.fn := old.first.symm.trans binding.binding.first
  exact positions.2.2.2.2.2 (congrArg memberId (Option.some.inj eq))

variable {p : Program} {m : Memory} {s : Unique.Site} {q : Unique.Point}
  {k : Code} {vs : Stack} {f : String} {j : Nat}

abbrev during (f : String) (m : Memory) (s : Unique.Site) := OneField.ending m (site f s)
abbrev localMem (s : Unique.Site) (m : Memory) := Method.body shifted.owner s.loc .none m
abbrev after (f : String) (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  Method.padded (Unique.dispose (during f m s) q) 1
def finished (f : String) (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  OneField.retired (after f m s q) (site f s) (.ptr .int) (Unique.ptr q)

theorem separate (h : Support f m s q) (own : s.ownsBlock j) : q ≠ some j := by
  rintro rfl
  exact h.outside h.target own

theorem retained (h : Support f m s q) : Unique.Target (during f m s) q := by
  apply h.target.transport
  intro j eq _
  have ne : s.root ≠ j := fun e => separate h (.inl e.symm) eq
  simp [during,OneField.ending,OneField.replace,site,ne]

/-- Read the field on the target itself while the object is destroying.
    The real delete handles both the null and owning cases. -/
theorem dispose (h : Ready mapped.field.id m s q) :
    Exec p command (localMem s (during mapped.field.id m s))
      (localMem s (Unique.dispose (during mapped.field.id m s) q)) := by
  let mid := during mapped.field.id m s
  have active : Method.Direct mid s.loc ((site mapped.field.id s).header .destroying)
      shifted.owner := h.direct.destroying
  have field : Slot mid s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.slot.transport (by simp [mid,OneField.ending,OneField.replace,site,
      Unique.Site.field,Nat.ne_of_lt h.support.before]) h.slot.runtime
  have member : (localMem s mid).member (.loc s.loc) mapped.field.id = .ok (.loc s.field) :=
    active.inside.member (f := ⟨mapped.field.id,false,some s.field,0⟩) rfl rfl
  have target : Unique.Target (localMem s mid) q :=
    (retained h.support).transport (fun _ _ lt => Method.prior lt)
  have commute : Unique.dispose (localMem s mid) q = localMem s (Unique.dispose mid q) := by
    cases q with
    | none => rfl
    | some j =>
      let ext := (Extension.call shifted.owner s.loc .none).thenDo .scope
      exact ext.commute _ j none (Unique.Target.bound (retained h.support))
  rw [← commute]
  exact Exec.discard (target.delete (eval_read (Eval.member (active.self trivial) member)
    (Method.slot field) (Unique.ptr_readable q)))

theorem release (h : Support f m s q) :
    Unique.Post (during f m s) (after f m s q) 1 (fun _ => False) q :=
  Unique.after_dispose (retained h) (fun _ impossible => impossible.elim) (Changes.holes _ 1 _)

theorem prior (h : Support f m s q) (own : s.ownsBlock j) :
    (after f m s q).blocks[j]? = (during f m s).blocks[j]? := by
  apply (release h).other _ _ id (separate h own)
  simp only [during,OneField.ending,OneField.replace,Array.size_setIfInBounds]
  exact own.elim (fun e => e.symm ▸ Nat.lt_trans h.before h.bound) (fun e => e.symm ▸ h.bound)

/-- Real destructor entry, exact command, return into the barrier,
    member teardown, and the second barrier before resuming k. -/
theorem path (checked : shifted.In p 3 15) (h : Ready mapped.field.id m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy shifted.call.key (.loc s.loc) :: k) vs m)
      (.live k vs (finished mapped.field.id m s q)) [.entered ⟨s.loc,0,shifted.call.key⟩] := by
  let c := site mapped.field.id s
  have enter := OneField.enter (s := c) (body := shifted.fn.body) (k := k) (vs := vs)
    (checked.voidCall rfl rfl) shifted.nonemptyKey h.support.nz h.support.header h.slot.runtime room
  have shape : shifted.fn.body = .seq [.block [command]] := rfl
  rw [shape] at enter
  have root : (after mapped.field.id m s q).blocks[s.root]? = some (some (c.header .destroying)) :=
    (prior h.support (.inl rfl)).trans h.direct.destroying.present
  have field : (after mapped.field.id m s q).blocks[s.member]? = some (some (s.image q)) := by
    rw [prior h.support (.inr rfl)]
    simp only [during,OneField.ending,OneField.replace,site,
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.support.before)]
    exact h.slot.present
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ((dispose h _ _).trans ?_)))
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: OneField.tail c k) (.unit :: vs)
    (Method.frame shifted.owner s.loc .none (Unique.dispose (during mapped.field.id m s) q))) rfl rfl ?_
  refine Method.leave.trans (To.step rfl rfl (To.step rfl rfl ?_))
  exact (OneField.teardown (s := c) (t := .ptr .int) (v := Unique.ptr q)
    h.support.before root field rfl).trans (Segment.one rfl rfl)

theorem retired (h : Ready f m s q) : Unique.Destroyed s q m (finished f m s q) := by
  have post := release h.support
  have bound := h.support.bound
  have before := h.support.before
  have length : (during f m s).blocks.size = m.blocks.size := by
    simp [during,OneField.ending,OneField.replace]
  have size := post.size.trans (congrArg (· + 1) length)
  have other : ∀ j, ¬ s.ownsBlock j →
      (finished f m s q).blocks[j]? = (after f m s q).blocks[j]? := by
    intro j ne
    have a : s.root ≠ j := fun e => ne (.inl e.symm)
    have b : s.member ≠ j := fun e => ne (.inr e.symm)
    simp [finished,OneField.retired,OneField.replace,site,a,b]
  have scopes : (finished f m s q).scopes = m.scopes := post.scopes
  refine ⟨scopes,by simpa [Memory.constantFloor,scopes] using h.slot.runtime,?_,?_,?_,?_⟩
  · simp only [finished,OneField.retired,OneField.replace,Array.size_setIfInBounds,size]
  · rw [other _ (by unfold Unique.Site.ownsBlock; omega)]
    exact post.retired _ (Nat.le_of_eq length) (by omega)
  · rintro j (own|freed)
    · rcases own with rfl|rfl
      · simp [finished,OneField.retired,OneField.replace,site,size,Ne.symm (Nat.ne_of_lt before),
          show s.root < m.blocks.size + 1 by omega]
      · simp [finished,OneField.retired,OneField.replace,site,size,show s.member < m.blocks.size + 1 by omega]
    · exact (other j (fun own => separate h.support own freed)).trans (post.freed j freed)
  · intro j lt ne
    have diff : s.root ≠ j := fun e => ne (.inl (.inl e.symm))
    rw [other _ (fun own => ne (.inl own)),post.other j (by rwa [length]) id (fun eq => ne (.inr eq))]
    simp [during,OneField.ending,OneField.replace,site,diff]

/-- The ticket batch records class, addresses and pointer type. No field
    spelling occurs in the tickets. Recheck coverage on the new header. -/
theorem covers (h : Support f m s q) :
    Covers m (OwnerDestroy.record s q) s.ownsBlock := by
  intro key e valid own
  simp only [OwnerDestroy.record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases own with root|member
  · exact .inl (valid.record (name := shifted.owner) root h.header rfl)
  · obtain ⟨_,present⟩ := h.member
    exact .inr (valid.single member present rfl)

theorem realize (checked : shifted.In p 3 15) :
    Owner.Destroy p shifted.call.key (Owner.Move.view mapped.field.id) := by
  intro γ m s x k vs sup room
  change Support mapped.field.id m s (Unique.targetOf x) at sup
  dsimp only [Owner.Move.view]
  apply Rule.inspect (sup.read (x := x))
  intro h
  have gone := retired h
  refine Rule.lift (out := finished mapped.field.id m s (Unique.targetOf x)) (exit := .fall)
    (path checked h room) ?_
  have cover := (covers sup).append (Unique.payload.covers (h := x) sup.target)
  have exchange := heap.exchange (γ := γ) (ys := []) cover (by simp) (by simp) (by simp)
    gone.other gone.runtime
  unfold OwnerDestroy.resources
  iintro H
  imod exchange $$ H with ⟨W,-⟩
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,gone⟩

theorem directAB :
    Owner.Destroy Pair.clientAB shifted.call.key (Owner.Move.view mapped.field.id) :=
  realize binding

open ShiftTest (b)
open Transport (Action)

/-- Only the incoming memory is expressed in source coordinates. -/
theorem prepare (h : OwnerDestroy.Supports m s q) :
    Support mapped.field.id (b.action.memory m) s q := by
  obtain ⟨v,present⟩ := h.member
  refine ⟨h.nz,h.before,Action.present h.header,⟨v,Action.present present⟩,?_⟩
  cases q with
  | none => trivial
  | some j =>
    obtain ⟨block,allocation,plain⟩ := h.target
    have stored := Action.present (a := b.action) allocation.present
    rw [Action.outside (by rw [allocation.ty]; simp)] at stored
    exact ⟨block,{allocation with present := stored},plain⟩

variable {u : Unique.Site} {h : Unique.Holding}

theorem destroy (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [.entered ⟨u.loc,0,OwnerDestroy.dropB.call.key⟩] ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) :=
  directAB γ _ u h k vs (prepare support) (by rw [Action.size]; exact room)

#print axioms binding
#print axioms rejectPrefix
#print axioms positions
#print axioms rejectOldRead
#print axioms separate
#print axioms retained
#print axioms dispose
#print axioms release
#print axioms prior
#print axioms path
#print axioms retired
#print axioms covers
#print axioms realize
#print axioms directAB
#print axioms prepare
#print axioms destroy

end DirectB
