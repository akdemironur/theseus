import Theseus.Explore
namespace Theseus.StateMatch

/-! Exact positive equality certificates for optionally merging duplicate jobs.
No comparison failure licenses dropping a job. -/
set_option maxHeartbeats 4000000

abbrev Test {α : Type} (a b : α) := Option (PLift (a = b))
private class Same (α : Type) where
  same : (a b : α) → Test a b
open Same

local instance (priority := low) {α : Type} [DecidableEq α] : Same α :=
  ⟨fun a b => if e : a = b then some ⟨e⟩ else none⟩

private def app {α β : Type} {f g : α → β} {x y : α} (left : Test f g) (right : Test x y) :
    Test (f x) (g y) :=
  match left, right with
  | some l, some r => some ⟨congr l.down r.down⟩
  | _,_ => none

private def sameList {α : Type} [Same α] : (a b : List α) → Test a b
  | [], [] => some ⟨rfl⟩
  | a::as,b::bs =>
    match same a b with
    | none => none
    | some e => app (app (some ⟨rfl⟩) (some e)) (sameList as bs)
  | _,_ => none

local instance {α : Type} [Same α] : Same (List α) := ⟨sameList⟩

local instance {α β : Type} [Same α] [Same β] : Same (α × β) where
  same
    | (a,b),(c,d) => app (app (some ⟨rfl⟩) (same a c)) (same b d)

local instance {α : Type} [Same α] : Same (Option α) where
  same
    | some a,some b => app (some ⟨rfl⟩) (same a b)
    | none,none => some ⟨rfl⟩
    | _,_ => none

local instance {α : Type} [Same α] : Same (Array α) where
  same a b :=
    match same a.toList b.toList with
    | some h => some ⟨Array.toList_inj.mp h.down⟩
    | none => none

local macro "compareFields" : tactic => `(tactic|
  repeat' first | exact some ⟨rfl⟩ | apply app | exact same _ _)

local macro "compareAlternatives" : tactic => `(tactic|
  (intro a b; cases a <;> cases b <;> first | compareFields; done | exact none))

local instance : Same Cat := ⟨by compareAlternatives⟩
local instance : Same Info := ⟨by compareAlternatives⟩
local instance : Same Jump := ⟨by compareAlternatives⟩
local instance : Same UnionData := ⟨by compareAlternatives⟩
local instance : Same Member := ⟨by compareAlternatives⟩
local instance : Same CallOp := ⟨by compareAlternatives⟩
local instance : Same Scalar.Unary := ⟨by compareAlternatives⟩
local instance : Same Scalar.Join := ⟨by compareAlternatives⟩

/- For nested inductives, compare constructor indices first. The eliminator
then exposes exactly the fields of the corresponding constructor on both
sides. The depth budget only limits efforts to find a duplicate. On
exhaustion we keep both jobs. -/
private def comparisonDepth := 256

private def sameValue : Nat → (a b : Value) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Value := ⟨sameValue n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Value.ctorElim (motive_1 := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Value := ⟨sameValue comparisonDepth⟩

private def sameExpr : Nat → (a b : Expr) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Expr := ⟨sameExpr n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Expr.ctorElim (motive_1 := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Expr := ⟨sameExpr comparisonDepth⟩

private def sameStmt : Nat → (a b : Stmt) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Stmt := ⟨sameStmt n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Stmt.ctorElim (motive_1 := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Stmt := ⟨sameStmt comparisonDepth⟩

/-- Compare the full tree including its shape. The tree's well-formedness
proof is irrelevant once the fields agree. -/
private abbrev Cells := Std.DTreeMap.Internal.Impl Nat (fun _ => Value)

private def sameCells : (a b : Cells) → Test a b
  | .leaf,.leaf => some ⟨rfl⟩
  | .inner n k v l r,.inner n' k' v' l' r' =>
    app (app (app (app (app (some ⟨rfl⟩) (same n n')) (same k k')) (same v v'))
      (sameCells l l')) (sameCells r r')
  | _,_ => none

local instance : Same (Std.TreeMap Nat Value) where
  same
    | ⟨⟨a,_⟩⟩,⟨⟨b,_⟩⟩ =>
      match sameCells a b with
      | none => none
      | some h => some ⟨by cases h.down; rfl⟩

local instance : Same Block := ⟨by compareAlternatives⟩

local instance : Same Scope := ⟨by compareAlternatives⟩

local instance : Same Memory := ⟨by compareAlternatives⟩

local instance : Same Global := ⟨by compareAlternatives⟩

local instance : Same ModuleLink := ⟨by compareAlternatives⟩

local instance : Same ExceptionObject := ⟨by compareAlternatives⟩

local instance : Same CallStage := ⟨by compareAlternatives⟩

local instance : Same UnionTarget := ⟨by compareAlternatives⟩

private def sameCallTree : Nat → (a b : CallTree) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same CallTree := ⟨sameCallTree n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine CallTree.ctorElim (motive := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same CallTree := ⟨sameCallTree comparisonDepth⟩

private def sameScalarTerm : Nat → (a b : Scalar.Term) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Scalar.Term := ⟨sameScalarTerm n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Scalar.Term.ctorElim (motive := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Scalar.Term := ⟨sameScalarTerm comparisonDepth⟩

private def sameScalarContext : Nat → (a b : Scalar.Context) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Scalar.Context := ⟨sameScalarContext n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Scalar.Context.ctorElim (motive := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Scalar.Context := ⟨sameScalarContext comparisonDepth⟩

private def sameInstr : Nat → (a b : Instr) → Test a b
  | 0,_,_ => none
  | n+1,a,b =>
    letI : Same Instr := ⟨sameInstr n⟩
    if h : a.ctorIdx = b.ctorIdx then by
      cases a <;> refine Instr.ctorElim (motive_1 := fun t => Test _ t) _ b h ?_
      all_goals constructor; intros; compareFields
    else none

local instance : Same Instr := ⟨sameInstr comparisonDepth⟩

/-- Only live states are merged. Compare code and value stacks before the store. -/
def check : (s t : State) → Test s t
    | .live k vs m,.live l ws n =>
      match same k l with
      | none => none
      | some code =>
        match same vs ws with
        | none => none
        | some stack => app (app (app (some ⟨rfl⟩) (some code)) (some stack)) (same m n)
    | _,_ => none

theorem sound {s t : State} (h : (check s t).isSome) : s = t :=
  ((check s t).get h).down

end Theseus.StateMatch
