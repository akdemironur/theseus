import MixedSource
import Theseus.Framework.MixedTable
import Theseus.Applications.Mixed.ClassModels

/-! Contract-only client of the combined translation. Supply the two
implementation witnesses in MixedLink. To regenerate from the repository
root with the framework dependencies built, choose a new external
directory `$out` and use the following commands. Repeat each import
without `--write` for native readback.

```sh
tool=.lake/build/bin/theseus
src=tests/framework/views/mixed_list
export LEAN_NUM_THREADS=1
"$tool" import "$src.hpp" "$out/MixedHeader.lean" --name Theseus.Tests.MixedSource.header --library --include examples/library --declarations --write
"$tool" import "$src.cpp" "$out/MixedSource.lean" --name Theseus.Tests.MixedSource.program --link "$src.hpp" --include examples/library --declarations --write
export LEAN_PATH="$out"
lake env lean -j1 -R . -o .lake/build/lib/lean/Theseus/Framework/MixedTable.olean Theseus/Framework/MixedTable.lean
for unit in MixedHeader MixedSource; do
  lake env lean -j1 -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
for unit in MixedList MixedLink; do
  lake env lean -j1 -R tests/framework/views -o "$out/$unit.olean" "tests/framework/views/$unit.lean"
done
```
-/
noncomputable section
namespace Theseus.Tests.MixedList
open Applications.Mixed Framework.Automatic MixedSource

variable {V : Class.Realization Chains.shape} {W : Class.Realization Owner.shape}

theorem client (both : Together program (Class.table V) (Class.table W))
    (start : Class.DefaultCtor program V) (acquire : Class.DefaultCtor program W)
    (push : Class.IntCall program V Chains.insert)
    (see : Class.Query program V Chains.vacant) (look : Class.Query program W Owner.target) :
    Complete program 42 := by
  cpp_client

abbrev Item := Class.Object Chains.Model ⊕ Class.Object Owner.Model

def inventory (xs : Chains.Model) : List Item :=
  [.inl ⟨"d19",7,[]⟩,.inr ⟨"d18",4,(5,none)⟩,.inl ⟨"d17",1,xs⟩]

def finalItems := inventory [(12,6)]

abbrev tables (V : Class.Realization Chains.shape) (W : Class.Realization Owner.shape) :=
  (Class.table V).sum (Class.table W)

open Iris Iris.BI
local bi (IProp Logic.CppGF)

theorem project (V : Class.Realization Chains.shape) (W : Class.Realization Owner.shape)
    (γ : GName) :
    (tables V W).bundle γ finalItems =
      iprop((Class.table V).bundle γ [⟨"d19",7,[]⟩,⟨"d17",1,[(12,6)]⟩] ∗
        (Class.table W).bundle γ [⟨"d18",4,(5,none)⟩]) :=
  MixedTable.resources _ _ _ _

/-- The push selects the oldest binding through both newer ones.
The slot coordinate is 1 plus the three constructor charges. -/
theorem insert (V : Class.Realization Chains.shape) (W : Class.Realization Owner.shape)
    (push : Class.IntCall program V Chains.insert) :
    ∃ e, (statements program)[3]? = some (.eval e) ∧
      Expression (tables V W).book program (inventory []) 10 e .unit finalItems 8 := by
  let pos := "tests/framework/views/mixed_list.cpp:7:3"
  let e := Expr.call ⟨.void,.prvalue,pos⟩ Chains.insert.name
    [.unary ⟨.ptr (.record "IntList"),.prvalue,pos⟩ "&" false
      (.var ⟨.record "IntList",.lvalue,pos⟩ "d17"),
     .lit ⟨.int,.prvalue,"tests/framework/views/mixed_list.cpp:7:20"⟩ 6]
  have step : (Class.table V).Operation program "d17" ⟨"d17",1,[]⟩ 10 e .unit
      ⟨"d17",1,[(12,6)]⟩ 8 :=
    push.invoke (x := 6) (by unfold Logic.Fits; decide) rfl (by decide)
  refine ⟨e,rfl,Table.Operation.lift (xs := inventory []) (ys := finalItems)
    (zs := [.inl ⟨"d19",7,[]⟩,.inr ⟨"d18",4,(5,none)⟩]) step (.inl _ (Class.table W)) ?_ rfl ?_ rfl⟩
  · exact .there (of_decide_eq_true rfl) (.there (of_decide_eq_true rfl) (.here rfl))
  · exact of_decide_eq_true rfl

theorem interleaving (V : Class.Realization Chains.shape) (W : Class.Realization Owner.shape)
    {m : Memory} {rest : List Scope} (frame : Frame (tables V W).book finalItems rest 21 m) :
    m.actions = [(Chains.shape.dtor,.loc ⟨7,0⟩),(Owner.shape.dtor,.loc ⟨4,0⟩),
      (Chains.shape.dtor,.loc ⟨1,0⟩)] ∧
    (tables V W).charge finalItems = 6 ∧
    (tables V W).separate finalItems :=
  ⟨Table.actions (T := tables V W) (xs := finalItems) frame.live frame.scopes rfl,
   MixedTable.charge _ _ _,of_decide_eq_true rfl⟩

theorem live {m : Memory} {rest : List Scope}
    (frame : Frame (tables V W).book finalItems rest 21 m) (j : Nat) :
    (∃ b, m.blocks[j]? = some (some b)) ↔
      ((Class.table V).book.owns (MixedTable.left finalItems) j ∧
        ¬(Class.table W).book.owns (MixedTable.right finalItems) j) ∨
      ((Class.table W).book.owns (MixedTable.right finalItems) j ∧
        ¬(Class.table V).book.owns (MixedTable.left finalItems) j) :=
  MixedTable.coverage frame (interleaving V W frame).2.2 j

/-- Both providers keep the caller's unrelated blocks, even without a
cover. With this client's frame every block is reclaimed. -/
theorem cleanup {m out : Memory} {rest : List Scope}
    (after : Remaining (tables V W).book finalItems rest m out 6) :
    (∀ b, out.blocks[11]? = some (some b) ↔ m.blocks[11]? = some (some b)) ∧
    (Frame (tables V W).book finalItems rest 21 m → reclaimed out ∧ out.blocks.size = 27) := by
  refine ⟨?_,fun frame => ⟨after.empty frame,by rw [after.size,frame.size]⟩⟩
  intro b
  rw [MixedTable.remaining after]
  simp [Ledger.owns,Table.book,MixedTable.left,MixedTable.right,finalItems,inventory,
    Class.table,Class.Shape.owned,Chains.shape,Owner.shape,Sum.elim]

theorem lostOwner {m : Memory} {rest : List Scope}
    (frame : Frame (tables V W).book finalItems rest 21 m) :
    ¬(∀ j b, m.blocks[j]? = some (some b) →
       (Class.table V).book.owns (MixedTable.left finalItems) j) := by
  intro cover
  have owner : (Class.table W).book.owns (MixedTable.right finalItems) 4 :=
    ⟨⟨"d18",4,(5,none)⟩,.head _,.head _⟩
  obtain ⟨b,present⟩ := (tables V W).book.present
    (frame.live (.inr ⟨"d18",4,(5,none)⟩) (.tail _ (.head _))) (.head _)
  exact MixedTable.disjoint (interleaving V W frame).2.2 (cover _ _ present) owner

theorem garbage {m : Memory} {rest : List Scope} {b : Block}
    (extra : m.blocks[11]? = some (some b)) :
    ¬Frame (tables V W).book finalItems rest 21 m := by
  intro frame
  have owned := frame.cover _ _ extra
  simp [Ledger.owns,Table.book,Table.sum,Class.table,Class.Shape.owned,Chains.shape,
    Owner.shape,tables,finalItems,inventory,Sum.elim] at owned

theorem wrongTag {next : Item} {zs ys : List Item} :
    ¬Edit (tables V W).id "d17" (.inr ⟨"d17",1,(2,none)⟩) next finalItems zs zs ys := by
  intro cut
  have mem := cut.before.mem_iff.mpr (.head _)
  simp [finalItems,inventory] at mem

/-- The two registration controls target exactly the same imported
declaration, post-state and charge as this successful constructor. -/
def first := ((statements program)[0]?).getD .skip

theorem firstStep (both : Together program (Class.table V) (Class.table W))
    (start : Class.DefaultCtor program V) :
    Command both.provider.ledger program [] 1 first [.inl ⟨"d17",1,[]⟩] 3 := by
  cpp_apply_operation
  all_goals first | rfl | exact of_decide_eq_true rfl

/-- error: no matching operation rule -/
#guard_msgs in
example (both : Together program (Class.table V) (Class.table W)) :
    Command both.provider.ledger program [] 1 first [.inl ⟨"d17",1,[]⟩] 3 := by
  cpp_apply_operation

/-- error: multiple matching operation rules -/
#guard_msgs in
example (both : Together program (Class.table V) (Class.table W))
    (start : Class.DefaultCtor program V) (duplicate : Class.DefaultCtor program V) :
    Command both.provider.ledger program [] 1 first [.inl ⟨"d17",1,[]⟩] 3 := by
  cpp_apply_operation

end Theseus.Tests.MixedList
