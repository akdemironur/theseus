import Theseus.Framework.Automatic.PublicClass

/-! Folds of arbitrarily many calls on a named receiver. The input is a
slice of source statements. The client need not prescribe an intermediate
state or describe a sequence of method invocations. -/
noncomputable section
namespace Theseus.Framework.Automatic.Class
open Logic

variable {σ : Type} {D : Shape σ} {op : Unary σ} {obs : Observer σ}
  {p : Program} {V : Realization D} {id : String} {root : Nat} {z : Int}

structure Cursor (σ : Type) where
  state : σ
  next : Nat

namespace Cursor

variable {s t : Cursor σ} {c : Stmt} {ss tail : List Stmt}

def binding (s : Cursor σ) (id : String) (root : Nat) : Object σ :=
  ⟨id,root,s.state⟩

private instance (x : Int) : Decidable (Fits x) := by unfold Fits; infer_instance

/-- Match the actual receiver, declaration and argument form. Include all
charges, even if a call discards its answer or leaves the model unchanged. -/
def advance (D : Shape σ) (op : Unary σ) (obs : Observer σ)
    (id : String) (s : Cursor σ) : Stmt → Option (Cursor σ)
  | .eval (.call _ key [.unary ⟨.ptr (.record cls),.prvalue,_⟩ "&" false (.var _ obj),
      .lit ⟨.int,.prvalue,_⟩ x]) =>
    if cls = D.name ∧ key = op.name ∧ obj = id ∧ Fits x ∧
        op.allowed s.state x = true ∧ s.next + op.cost s.state x ≤ 2^31 then
      some ⟨op.update s.next s.state x, s.next + op.cost s.state x⟩
    else none
  | .eval (.call _ key [.unary ⟨.ptr (.record cls),.prvalue,_⟩ "&" false
      (.cast ⟨.record cast,.lvalue,_⟩ "NoOp" (.var _ obj))]) =>
    if cls = D.name ∧ cast = D.name ∧ key = obs.name ∧ obj = id ∧
        obs.allowed s.state = true ∧ s.next + obs.cost s.state ≤ 2^31 then
      some ⟨s.state, s.next + obs.cost s.state⟩
    else none
  | _ => none

def fold (D : Shape σ) (op : Unary σ) (obs : Observer σ)
    (id : String) (s : Cursor σ) (ss : List Stmt) :=
  ss.foldlM (advance D op obs id) s

theorem order (V : Realization D) (a : Object σ) :
    (table V).ordered [a] := by
  simp [Table.ordered,Table.scope,Table.pending,Table.entry,Table.loc,table,
    Memory.interleaveExits]
  change ((a.root == a.root) && true) = true
  simp

theorem command (change : IntCall p V op) (read : Query p V obs)
    (ok : advance D op obs id s c = some t) :
    s.next ≤ t.next ∧ Command (table V).book p [s.binding id root] s.next c [t.binding id root] (t.next - s.next) := by
  unfold advance at ok
  split at ok
  · split at ok
    · rename_i matchOK
      obtain ⟨rfl,rfl,rfl,fit,allowed,space⟩ := matchOK
      cases ok
      refine ⟨Nat.le_add_right _ _,?_⟩
      simp only [Nat.add_sub_cancel_left]
      apply Command.discard
      exact Table.Operation.lift (change.invoke fit allowed space) (.refl _)
        (.here rfl) rfl (by simp [Table.separate]) (order _ _)
    contradiction
  · split at ok
    · rename_i matchOK
      obtain ⟨rfl,rfl,rfl,rfl,allowed,space⟩ := matchOK
      cases ok
      refine ⟨Nat.le_add_right _ _,?_⟩
      simp only [Nat.add_sub_cancel_left]
      apply Command.discard
      exact Table.Operation.lift (read.inspect allowed space) (.refl _)
        (.here rfl) rfl (by simp [Table.separate]) (order _ _)
    contradiction
  contradiction

/-- The abstract fold computes every intermediate credit. Only the
continuation after the last call remains to be verified. -/
theorem resume {last : End} (change : IntCall p V op) (read : Query p V obs)
    (ok : fold D op obs id s ss = some t)
    (rest : Run (table V).book p last [t.binding id root] t.next tail z) :
    Run (table V).book p last [s.binding id root] s.next (ss ++ tail) z := by
  induction ss generalizing s with
  | nil =>
    cases ok
    exact rest
  | cons line more ih =>
    simp only [fold,List.foldlM_cons] at ok
    cases step : advance D op obs id s line with
    | none => rw [step] at ok; cases ok
    | some m =>
      rw [step] at ok
      obtain ⟨le,first⟩ := command (root := root) change read step
      refine Run.step first ?_
      rw [Nat.add_sub_of_le le]
      exact ih ok

def beginAt (D : Shape σ) (root : Nat) : Cursor σ :=
  ⟨D.initial root, root + D.reserve⟩

theorem verify {i : Info} (start : DefaultCtor p V) (change : IntCall p V op) (read : Query p V obs)
    (entry : Entry p (.seq [.decl ⟨id,.record D.name,false⟩ (.construct i D.ctor [])] :: (ss ++ tail)))
    (ty : i.ty = .record D.name) (room : 1 + D.reserve ≤ 2^31)
    (ok : fold D op obs id (beginAt D 1) ss = some t)
    (rest : Run (table V).book p .normal [t.binding id 1] t.next tail z) :
    Complete p z := by
  refine Run.normal (table V).book entry ?_
  refine Run.step (Table.Introduction.lift (start.start ty room) (.refl _)
    (by simp [Table.separate]) (order _ _)) ?_
  exact resume change read ok rest

def finalRead (D : Shape σ) (obs : Observer σ) (id : String)
    (i l : Info) (pos arg : String) :=
  Expr.call i obs.name [.unary ⟨.ptr (.record D.name),.prvalue,pos⟩ "&" false
    (.cast ⟨.record D.name,.lvalue,arg⟩ "NoOp" (.var l id))]

variable {i l : Info} {pos arg : String}

theorem observe (read : Query p V obs)
    (ok : obs.allowed s.state = true) (room : s.next + obs.cost s.state ≤ 2^31) :
    Expression (table V).book p [s.binding id root] s.next (finalRead D obs id i l pos arg)
      (obs.result s.state) [s.binding id root] (obs.cost s.state) :=
  Table.Operation.lift (read.inspect ok room) (.refl _) (.here rfl) rfl
    (by simp [Table.separate]) (order _ _)

theorem finish (clean : WithInt p (table V)) (read : Query p V obs)
    (ok : obs.allowed s.state = true) (answer : obs.result s.state = .num z)
    (room : s.next + obs.cost s.state + D.cleanup s.state ≤ 2^31) :
    Run (table V).book p .normal [s.binding id root] s.next
      [.ret (some (finalRead D obs id i l pos arg))] z := by
  refine Run.ret (cost := obs.cost s.state) (ys := [s.binding id root]) ?_ rfl
    (Table.Destructor.cleanup clean.destroy) room
  rw [← answer]
  exact observe read ok (by omega)

/-- A boolean observer can select an early return from a nested block.
Both exits consume the destructor charge. -/
theorem choose {b : Bool} {yes no : Int} {a d : Info}
    (clean : WithInt p (table V)) (read : Query p V obs)
    (ok : obs.allowed s.state = true) (answer : obs.result s.state = boolean b)
    (first : literal a yes = .num yes) (second : literal d no = .num no)
    (room : s.next + obs.cost s.state + D.cleanup s.state ≤ 2^31) :
    Run (table V).book p .normal [s.binding id root] s.next
      [.branch (finalRead D obs id i l pos arg) (.block [.ret (some (.lit a yes))]) .skip,
       .ret (some (.lit d no))] (if b then yes else no) := by
  refine Run.branch (cost := obs.cost s.state) (ys := [s.binding id root]) (b := b) ?_ ?_
  · rw [← answer]
    exact observe read ok (by omega)
  cases b
  · exact Run.skip (Run.ret (Expression.literalInt second) rfl
      (Table.Destructor.cleanup clean.destroy) room)
  · exact Run.inner (Local.literalInt first) rfl (Table.Destructor.cleanup clean.destroy) room

end Cursor

open Lean Meta Elab Tactic

/-- Fold the call prefix of a main ending in a single observation, or an
observation selecting between two literal returns. Inputs are the public
laws. The proof kernel checks the source split and every computed guard. -/
elab "cpp_series " cleanup:term:arg start:term:arg act:term:arg test:term:arg : tactic =>
    withMainContext do
  let_expr Complete p _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a Complete result for the imported program"
  let code ← Term.exprToSyntax (← mkAppM ``statements #[p])
  evalTactic (← `(tactic| first
    | (refine Cursor.verify (ss := ($code).tail.dropLast)
        $start $act $test rfl rfl (by decide) rfl ?_
       exact Cursor.finish $cleanup $test rfl rfl (by decide))
    | (refine Cursor.verify (ss := ($code).tail.dropLast.dropLast)
        $start $act $test rfl rfl (by decide) rfl ?_
       first
       | exact Cursor.choose (b := true) $cleanup $test rfl rfl rfl rfl (by decide)
       | exact Cursor.choose (b := false) $cleanup $test rfl rfl rfl rfl (by decide))))

end Theseus.Framework.Automatic.Class
