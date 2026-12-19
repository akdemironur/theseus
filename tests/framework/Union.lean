import Theseus.Applications.ChainCallerFinish
import Theseus.Applications.Mixed.Methods

/-! Open operation and cleanup laws over the two existing public interfaces.
No implementation, source-specific caller, or generated run is imported. -/
noncomputable section
namespace Theseus.Tests.Union
open Applications Library Framework.Automatic

variable {p : Program} {V : IntList.View} {W : Unique.View}
  {s : Unique.Site} {h : Unique.Holding} {i l k u : Info} {n : Nat}

abbrev Inventory := Lists.Binding ⊕ Unique.Item

def both (V : IntList.View) (W : Unique.View) :=
  (Lists.table V).sum (Mixed.Owner.table W)

/-- The active objects from either family may be arbitrarily interleaved. -/
example (lists : IntList.Destroy p V) (owners : Unique.Destroy p W) (xs : List Inventory) :
    Cleanup (both V W).book p xs ((both V W).charge xs) :=
  Table.Destructor.cleanup (Table.Destructor.sum (Lists.discharge lists) (Mixed.Owner.discharge owners))

example (V : IntList.View) (W : Unique.View) (a : Unique.Item)
    (site : IntList.Site) (nodes : List IntList.Node) :
    (both V W).charge [.inr a,.inl (.chain site nodes)] = 1 + (2 + nodes.length) := by
  simp only [both,Table.charge,Table.sum,Lists.table,Mixed.Owner.table,Sum.elim,Nat.add_zero]

/-- Install a default-constructed owner after any valid prefix. -/
example (call : Unique.Empty p W) (id : String) (type : i.ty = Unique.ty)
    (space : n+3 ≤ 2^31) (xs : List Inventory)
    (apart : (both V W).separate (.inr ⟨⟨id,n,n+1⟩,none⟩::xs))
    (order : (both V W).ordered (.inr ⟨⟨id,n,n+1⟩,none⟩::xs)) :
    Command (both V W).book p xs n
      (.seq [.decl ⟨id,Unique.ty,false⟩ (.construct i Unique.emptyName [])])
      (.inr ⟨⟨id,n,n+1⟩,none⟩::xs) 3 :=
  Table.Introduction.lift (Mixed.Owner.empty call type space) (Table.Inclusion.inr _ _) apart order

/-- A list declared after the owner must survive get(). -/
example (call : Unique.Get p W) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n+1 ≤ 2^31) (a : Lists.Binding) (miss : a.name ≠ s.id)
    (apart : (both V W).separate [.inl a,.inr ⟨s,h⟩])
    (order : (both V W).ordered [.inl a,.inr ⟨s,h⟩]) :
    Expression (both V W).book p [.inl a,.inr ⟨s,h⟩] n
      (.call u Unique.getName [.unary i "&" false (.cast l "NoOp" (.var k s.id))])
      (Unique.ptr (Unique.targetOf h)) [.inl a,.inr ⟨s,h⟩] 1 := by
  refine Table.Operation.lift (zs := [.inl a]) (Mixed.Owner.get (s := s) (h := h) call ty cast space)
    (Table.Inclusion.inr (Lists.table V) _) ?_ rfl apart order
  exact .there miss (.here rfl)

example {α : Type} (V : IntList.View) (W : Unique.View) (third : Table α) :
    Table.Inclusion (Lists.table V) (third.sum (both V W)) (Sum.inr ∘ Sum.inl) :=
  ((Table.Inclusion.refl _).trans (Table.Inclusion.inl _ _)).trans (Table.Inclusion.inr _ _)

/-- Distinct tags do not make aliases disjoint. Even just the dynamic
target of the owner must be kept away from the other output. -/
example (V : IntList.View) (W : Unique.View) (s : Unique.Site)
    (id : String) (j : Nat) (x y : Int) :
    ¬(both V W).separate [.inl (.output id j x),.inr ⟨s,some (j,y)⟩] := by
  intro bad
  have apart := (List.pairwise_cons.mp bad).1 _ (.head _)
  exact apart j (.head _) (.tail _ (.tail _ (.head _)))

/-- Neither the tag nor a matching root can silently remove a destructor charge. -/
example (V : IntList.View) (W : Unique.View) (a : Unique.Item) :
    ¬ Table.Inclusion (Mixed.Owner.table W) {both V W with cost := fun _ => 0} Sum.inr := by
  intro bad
  have e : 0 = 1 := bad.cost a
  contradiction

end Theseus.Tests.Union
