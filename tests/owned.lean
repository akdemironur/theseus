import Theseus.CoreAccess
import Theseus.OwnedLists
import Theseus.OwnedExample

/-! Local-rule regressions. Mutations here are deliberate malformed
inputs to the storage checks. They are not assumed reachable. -/
namespace Theseus.Owned.Tests

private def logBlock (v : Int) : Block :=
  {storage := .auto, size := 1, fill := .num v, cells := ∅, ty := some .int}

private def ownerBlock (id : String) (i g : Nat) : Block :=
  {storage := .auto, size := 1, fill := .uninit, cells := ∅, generation := g,
   localDecl := some id, ty := some (.record "Box"), recordBytes := 16,
   fields := [⟨"log",true,some ⟨1,0⟩,0⟩,
              ⟨"tag",false,some ⟨i+1,0⟩,8⟩,
              ⟨"child",false,some ⟨i+2,0⟩,12⟩]}

private def cell (i g : Nat) (v : Int) : Block :=
  {storage := .member, size := 1, fill := .num v, cells := ∅,
   position := some (i,8), generation := g, ty := some .int}

private def leaf (i g : Nat) : Block :=
  {storage := .member, size := 1, fill := .uninit, cells := ∅,
   position := some (i,12), generation := g, ty := some (.record "Leaf"),
   destructor := some "~Leaf",recordBytes := 1}

private def scope : Scope :=
  {names := [("b",⟨5,0⟩),("a",⟨2,0⟩),("log",⟨1,0⟩)],owned := [5,2,1],
   exits := [("~Box",.loc ⟨5,0⟩),("~Box",.loc ⟨2,0⟩)]}

private def state : Memory :=
  ⟨#[none, some (logBlock 0),
     some (ownerBlock "a" 2 2), some (cell 2 2 1), some (leaf 2 2),
     some (ownerBlock "b" 5 9), some (cell 5 9 2), some (leaf 5 9)], [scope]⟩

private def put (m : Memory) (i : Nat) (b : Block) :=
  {m with blocks := m.blocks.setIfInBounds i (some b)}

-- Roots of the same class in unrelated generations borrow one scalar.
#guard forest state
#guard owners state == [2,5]
#guard frame state (put state 1 (logBlock 3))
#guard !forest (put state 1 {(logBlock 0) with phase := .ended})
#guard !forest (put state 4 (leaf 2 1))
#guard !forest (put state 4 (leaf 5 2))
#guard !forest (put state 4 {(leaf 2 2) with position := some (2,8)})

-- Duplicate child binding, reference reclassified as owned, and a lost
-- cleanup registration are all rejected independently of user code.
private def extra (f : Member) :=
  let b := ownerBlock "a" 2 2
  put state 2 {b with fields := f :: b.fields}

#guard !forest (extra ⟨"other",false,some ⟨4,0⟩,12⟩)
#guard !forest (extra ⟨"other",false,some ⟨1,0⟩,16⟩)
#guard !forest {state with scopes := [{scope with exits := scope.exits.tail}]}
#guard !forest {state with scopes := [{scope with owned := 2 :: scope.owned}]}

-- Temporary lexical ownership must be removed at the actual transfer.
private def detached :=
  put (put state 2 {(ownerBlock "a" 2 2) with phase := .constructing}) 4
    {(leaf 2 2) with destructor := none}

private def provisional := detached.enter.onExit "~Leaf" (.loc ⟨4,0⟩)

#guard !forest detached
#guard forest provisional
#guard !forest (put provisional 4 (leaf 2 2))
#guard (provisional.adopt (.loc ⟨2,0⟩) ⟨"child",.record "Leaf",false⟩
  (.loc ⟨4,0⟩)).toOption.any fun out => forest out && frame provisional out

-- A one-tree edit plus an external effect is permitted. Two individually
-- well-formed trees cannot both have their scalar content changed.
private def one := put state 3 (cell 2 2 10)
private def both := put one 6 (cell 5 9 20)
#guard frame state (put one 1 (logBlock 3))
#guard forest both
#guard !frame state both
#guard frame state (state.endRecord (.loc ⟨2,0⟩))

-- The chronological ledger catches a swap even though the individual
-- trees still have the right registrations.
private def book : Ledger.Book :=
  {roots := [⟨⟨⟨5,0⟩,9,"~Box"⟩,.live,[⟨⟨7,0⟩,9,"~Leaf"⟩]⟩,
             ⟨⟨⟨2,0⟩,2,"~Box"⟩,.live,[⟨⟨4,0⟩,2,"~Leaf"⟩]⟩]}

private def swapped := {state with scopes := [{scope with exits := scope.exits.reverse}]}
#guard forest swapped
#guard rosters state book

-- Both stacks contain live eligible tickets but assigning one to
-- the other owner must fail even if every block remains unchanged.
private def crossed : Ledger.Book :=
  {roots := [⟨⟨⟨5,0⟩,9,"~Box"⟩,.live,[⟨⟨4,0⟩,2,"~Leaf"⟩]⟩,
             ⟨⟨⟨2,0⟩,2,"~Box"⟩,.live,[⟨⟨7,0⟩,9,"~Leaf"⟩]⟩]}

#guard Ledger.valid crossed (.live [.leave] [] state)
#guard !rosters state crossed
#guard Ledger.valid book (.live [.leave] [] state)
#guard !Ledger.valid book (.live [.leave] [] swapped)

-- A changed value preserves the route. A renamed field changes it.
private def renamed : Memory :=
  let x := ownerBlock "a" 2 2
  put state 2 {x with fields := x.fields.map fun f =>
    if f.id == "tag" then {f with id := "other"} else f}

#guard layout state one
#guard forest renamed
#guard !layout state renamed
#guard layout state (state.endRecord (.loc ⟨2,0⟩))
#guard !layout (state.endRecord (.loc ⟨2,0⟩)) state

example : Route state 2 [⟨"tag",false,some ⟨3,0⟩,8⟩] 3 .int := by
  exact .via (x := ownerBlock "a" 2 2) (a := ⟨3,0⟩) rfl (.inl ⟨"Box",rfl⟩)
    (.tail _ (.head _)) rfl rfl (.here (x := cell 2 2 1) rfl (.inr rfl) rfl rfl)

example (xs : List Bool) : CoreLife.Accepted (OwnedExample.program xs) :=
  OwnedExample.accepted xs

end Theseus.Owned.Tests
