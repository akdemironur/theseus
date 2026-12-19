import Theseus.Applications.QueueActions
import Theseus.Framework.MethodRefinement
import Theseus.Logic.SliceExchange

noncomputable section
namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {s : Site} {g n : Nat} {xs : List Int}
  {q : Buffer Int} {γ : GName}

def model (s : Site) (g n : Nat) : Model (concrete.obj s g n) (Buffer Int) where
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

theorem preserve (h : Live s n m) (cost : Nat) : Live s n (Method.padded m cost) :=
  h.frame (Changes.holes m cost (fun _ => False)) (by simp)

theorem size (link : Header.Linked library p) : SizeWith Certified p concrete := by
  intro s g n xs
  apply Model.verify (model s g n) (observe.link link) .none
  intro γ m q live relation ready
  exact Obligation.kept (length link ready relation) ready.runtime (preserve live _) relation

theorem push (link : Header.Linked library p) : PushWith Certified p concrete := by
  intro s g n xs x _
  apply Model.verify (model s g n) (insert.link link) (.val insert.argument x)
  intro γ m q live relation ready
  change Live s n m at live
  change Represents q n xs at relation
  change Ready m s q at ready
  have decision : pushes n xs x = if xs.length < n then xs ++ [x] else xs := rfl
  by_cases room : xs.length < n
  · simp only [decision,room,↓reduceIte]
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    have index := (relation.push_arithmetic live.limit room).2.2.1
    have read := List.getElem?_eq_getElem index
    apply Obligation.inspect (φ := Slot m (s.cell (slot q.capacity q.head q.count))
      b g .int .live (.num q.cells[slot q.capacity q.head q.count]))
    · dsimp only [model]
      iintro ⟨W,⟨-,F,-⟩,-⟩
      ihave %cell := slice.atBlock read hb $$ [$W $F]
      ipureintro
      exact cell
    intro cell
    have effects := push_changes ready room cell x
    have next : Live s n (pushAfter m s q b x) :=
      ⟨(ready.pushed b x).layout,effects.range live.range,live.limit⟩
    refine Obligation.finish (accept link ready relation live.limit room cell scalar x)
      next effects (relation.append room x) ?_
    dsimp only [model]
    iintro ⟨W,⟨H,A,S⟩,F⟩
    imod push_update ready read cell x $$ [$W $H $A] with ⟨W,H,A⟩
    imodintro
    iframe
  · simp only [decision,room,↓reduceIte]
    have atLimit := Nat.le_antisymm relation.bound (Nat.le_of_not_gt room)
    exact Obligation.kept (full link ready relation atLimit x) ready.runtime
      (preserve live _) relation

theorem pop (link : Header.Linked library p) : PopWith Certified p concrete := by
  intro s g n xs a j old outside
  apply Model.verify (model s g n) (takeOut.link link) (.ref takeOut.argument a)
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
    exact Obligation.kept (empty link ready relation target) ready.runtime
      (preserve live _) relation
  | cons x xs =>
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    apply Obligation.inspect (φ := Slot m (s.cell q.head) b g .int .live (.num x))
    · dsimp only [model]
      iintro ⟨W,⟨-,F,-⟩,-⟩
      ihave %cell := slice.atBlock relation.front hb $$ [$W $F]
      ipureintro
      exact cell
    intro cell
    have effects := pop_changes ready target outside x xs
    have next : Live s n (popAfter m s q a c x) :=
      ⟨(ready.popped outside c x).layout,effects.range live.range,live.limit⟩
    refine Obligation.finish (remove link ready relation live.limit cell scalar target outside)
      next effects relation.advance ?_
    dsimp only [model,popped,List.headD]
    rw [show q.advance.cells = q.cells by rfl]
    iintro ⟨W,⟨H,A,S⟩,F⟩
    imod pop_update ready target outside x $$ [$W $H $F] with ⟨W,H,F⟩
    imodintro
    iframe

end Theseus.Applications.Bounded
