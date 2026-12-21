import Blocks

/-! A dropped action or argument can escape a check of declaration names.
    Challenge body equality while retaining a valid scope graph. -/
namespace Blocks.Controls
open Theseus Framework Assembly

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def dropped : Program :=
  {Pair.ab with funcs := Pair.ab.funcs.modify 15 fun f => {f with body := .skip}}

theorem missingDelete :
    eligible dropped = true ∧ ids dropped = ids Pair.ab ∧
    dropped.funcs.map Func.name = Pair.ab.funcs.map Func.name ∧
    ∀ l r, ¬ Joined l r Pair.a Pair.b dropped := by
  refine ⟨by decide +kernel,rfl,rfl,?_⟩
  intro l r bad
  have slot := bad.embeddings.2.funcs.atSlot destroy.sourceDecl
  have wrong := congrArg (fun f => f.map Func.body) slot
  change some Stmt.skip = some (.seq _) at wrong
  cases Option.some.inj wrong

/-- Swap the two unsigned pointer arguments at the specialization site.
    Both variables are in scope, with equal referred types. -/
def exchange (s : String) : String :=
  if s == "d26" then "d27" else if s == "d27" then "d26" else s

def redirect : Stmt → Stmt
  | .block ss => .block (ss.map fun s => match s with
      | .eval e => .eval (renameExpr exchange e)
      | other => other)
  | other => other

def reversed : Program :=
  {Pair.ab with funcs := Pair.ab.funcs.modify 13 fun f => {f with body := redirect f.body}}

def argument (p : Program) : Option String := do
  let f ← p.funcs[13]?
  let .block ss := f.body | none
  let .eval (.specialization _ _ args) ← ss[11]? | none
  let .var _ id ← args[0]? | none
  return id

theorem wrongArgument :
    eligible reversed = true ∧ ids reversed = ids Pair.ab ∧
    argument Pair.ab = some "d26" ∧ argument reversed = some "d27" ∧
    ¬ Joined id inAB Pair.a Pair.b reversed := by
  refine ⟨by decide +kernel,rfl,rfl,rfl,?_⟩
  intro bad
  have same : reversed.funcs = Pair.ab.funcs := bad.methods.trans ab.methods.symm
  have wrong : some "d27" = some "d26" :=
    congrArg (fun fs => argument {funcs := fs}) same
  exact (by decide : "d27" ≠ "d26") (Option.some.inj wrong)

theorem overlap (q : Program) : ¬ Joined id id Pair.a Pair.b q := by
  intro bad
  have impossible := bad.injective
    (a₁ := .inl ⟨"d1",by decide +kernel⟩)
    (a₂ := .inr ⟨"d1",by decide +kernel⟩) rfl
  contradiction

theorem falseOrder : ¬ Joined id inAB Pair.a Pair.b Pair.ba := by
  intro bad
  have same : Pair.ba.records = Pair.ab.records := bad.types.trans ab.types.symm
  have wrong : some "OwnerCell" = some "Accumulator" :=
    congrArg (fun rs => rs.head?.map Record.name) same
  contradiction

#print axioms missingDelete
#print axioms wrongArgument
#print axioms overlap
#print axioms falseOrder
end Blocks.Controls
