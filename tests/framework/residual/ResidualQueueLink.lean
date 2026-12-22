import ResidualCalls
import Theseus.Framework.MethodRefinement
import Theseus.Library.Queue.Implementation
import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB
import Theseus.Library.Queue.Links

/-! Adapt the public QueueTransitions model and ownership lifts. The
    driver discharges all four MethodRun cuts. The unchanged constructor,
    size and destruction contracts come from the library. -/
noncomputable section
namespace ResidualCases.QueueTable
open Theseus Logic Logic.Indexed Library Library.Queue Library.Circular Framework Iris Iris.BI
local bi (IProp CppGF)

def queueModel (s : Queue.Site) (g n : Nat) : Model (concrete.obj s g n) (Buffer Int) where
  relates q xs := Represents q n xs
  valid m q := Ready m s q
  resources γ q := iprop(fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s)
  openState _ _ := .rfl
  closeState := by
    intro γ xs q relation
    change _ ⊢ representation s g n γ xs
    unfold representation
    iintro H
    iexists q
    iframe
    ipureintro
    exact relation
  recover := by
    intro γ m q live
    change Live s n m at live
    iintro ⟨H,F,_⟩
    iapply fields.ready live.layout $$ [$H $F]

theorem preserve {m : Memory} {s : Queue.Site} {n : Nat} (h : Live s n m) (cost : Nat) :
    Live s n (Method.padded m cost) :=
  h.frame (Changes.holes m cost (fun _ => False)) (by simp)

variable {p : Program} (link : Header.Linked library p) (d : Controls p)
include link d

theorem pushRule : PushWith Certified p concrete := by
  intro s g n xs x _
  let operation : Definition p := ⟨pushName,Source.push,Source.push_def link⟩
  apply Model.verify (queueModel s g n) operation (.val "d6" x)
  intro γ m q live relation ready
  change Live s n m at live
  change Represents q n xs at relation
  change Ready m s q at ready
  by_cases room : xs.length < n
  · simp only [pushes,room,↓reduceIte]
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    have index := (relation.push_arithmetic live.limit room).2.2.1
    have read := List.getElem?_eq_getElem index
    apply Obligation.inspect (φ := Slot m (s.cell (slot q.capacity q.head q.count))
      b g .int .live (.num q.cells[slot q.capacity q.head q.count]))
    · dsimp only [queueModel]
      iintro ⟨W,⟨-,F,-⟩,-⟩
      ihave %cell := slice.atBlock read hb $$ [$W $F]
      ipureintro
      exact cell
    intro cell
    have effects := push_changes ready room cell x
    have next : Live s n (pushAfter m s q b x) :=
      ⟨(ready.pushed b x).layout,effects.range live.range,live.limit⟩
    refine Obligation.finish (fun _ _ _ _ _ => pushSuccess link d ready relation live.limit room
      cell scalar) next effects (relation.append room x) ?_
    dsimp only [queueModel]
    iintro ⟨W,⟨H,A,S⟩,F⟩
    imod push_update ready read cell x $$ [$W $H $A] with ⟨W,H,A⟩
    imodintro
    iframe
  · simp only [pushes,room,↓reduceIte]
    have full := Nat.le_antisymm relation.bound (Nat.le_of_not_gt room)
    exact Obligation.kept (fun _ _ _ _ _ => pushFull link d ready relation full)
      ready.runtime (preserve live _) relation

theorem popRule : PopWith Certified p concrete := by
  intro s g n xs a j old outside
  let operation : Definition p := ⟨popName,Source.pop,Source.pop_def link⟩
  apply Model.verify (queueModel s g n) operation (.ref "d7" a)
  intro γ m q live relation ready
  change Live s n m at live
  change Represents q n xs at relation
  change Ready m s q at ready
  apply Obligation.inspect (φ := ∃ c, Slot m a c j .int .live (.num old))
  · unfold output integer
    iintro ⟨W,-,F⟩
    iapply Indexed.agreement $$ [$W $F]
  rintro ⟨c,target⟩
  cases xs with
  | nil =>
    exact Obligation.kept (fun _ _ _ _ _ => popEmpty link d ready relation target)
      ready.runtime (preserve live _) relation
  | cons x xs =>
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    apply Obligation.inspect (φ := Slot m (s.cell q.head) b g .int .live (.num x))
    · dsimp only [queueModel]
      iintro ⟨W,⟨-,F,-⟩,-⟩
      ihave %cell := slice.atBlock relation.front hb $$ [$W $F]
      ipureintro
      exact cell
    intro cell
    have effects := pop_changes ready target outside x xs
    have next : Live s n (popAfter m s q a c x) :=
      ⟨(ready.popped outside c x).layout,effects.range live.range,live.limit⟩
    refine Obligation.finish (fun _ _ _ _ _ => popSuccess link d ready relation live.limit cell
      scalar target outside) next effects relation.advance ?_
    dsimp only [queueModel,popped,List.headD]
    rw [show q.advance.cells = q.cells by rfl]
    iintro ⟨W,⟨H,A,S⟩,F⟩
    imod pop_update ready target outside x $$ [$W $H $F] with ⟨W,H,F⟩
    imodintro
    iframe

theorem install : CertifiedSpec p concrete :=
  ⟨construct_certified link,pushRule link d,popRule link d,size_certified link,destroy_certified p⟩

omit link d

def Both : Prop :=
  VerifiedMain clientA (· = 0) (fun _ => False) ∧
  VerifiedMain clientB (· = 20) (fun _ => False)

theorem clients (source : ∀ {p}, Header.Linked library p → Controls p) : Both :=
  ⟨ClientA.caller rfl (install linkA (source linkA)).sequential,
   ClientB.caller rfl (install linkB (source linkB)).sequential⟩

theorem interpretedPair : Both := clients directControls
theorem sharedPair : Both := clients normalizedControls
theorem residualPair : Both := clients compiledControls

#print axioms install
#print axioms interpretedPair
#print axioms sharedPair
#print axioms residualPair

end ResidualCases.QueueTable
end
