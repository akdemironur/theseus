import Theseus.Library.Mini.TrackedMoveRules
import Theseus.Library.Mini.TrackedCreator
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

example : Tracked.Transfer.Assignment program Tracked.concrete ∧
    Tracked.Transfer.Constructor program Tracked.concrete :=
  ⟨Tracked.Transfer.assignment linked,Tracked.Transfer.constructor linked⟩

-- The two elements can be associated with different plans.
example {m : Memory} {q r : Plan} {x y : Item} (left : ItemAt m q x) (right : ItemAt m r y)
    (apart : ∀ j, x.owns j → ¬y.owns j) (i : Info) (k : Code) (vs : Stack)
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    ∃ out, To program (.live (.invoke i trackedAssignName [0,1] :: k)
      (.loc y.loc :: .ptr x.loc :: vs) m) (.live k (.loc x.loc :: vs) out) ∧
      ItemAt out q ⟨x.root,y.value⟩ ∧ ItemAt out r ⟨y.root,0⟩ := by
  obtain ⟨out,step,_,dst,src⟩ := Tracked.Transfer.assign (i := i) (order := [0,1])
    (stack := .loc y.loc :: .ptr x.loc :: vs) (vs := vs) linked left right apart rfl ordinary space
  exact ⟨out,step,dst,src⟩

example {m : Memory} {q : Plan} {x : Item} (h : ItemAt m q x)
    (i : Info) (k : Code) (vs : Stack)
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To program (.live (.invoke i trackedAssignName [0,1] :: k)
      (.loc x.loc :: .ptr x.loc :: vs) m) (.live k (.loc x.loc :: vs) (Method.padded m 1)) :=
  Tracked.Transfer.self linked h rfl ordinary space

example {m out : Memory} {x : Item} (moved : Tracked.Transfer.Constructed m out x) :
    (Tracked.Transfer.target m x).loc ≠ x.loc := by
  intro same
  have eq := congrArg Addr.block same
  have root : m.blocks.size = x.root := eq
  exact moved.apart _ (show (Tracked.Transfer.target m x).owns x.root by
    simp [Tracked.Transfer.target,Item.owns,root]) (by simp [Item.owns])
