import Theseus.Framework.Client
import Theseus.Framework.SelectionMode
import Theseus.Library.Concurrent.FifoExtract

/-! Checked client registration for the frozen concurrent queue ABI.
The parser recovers worker scripts, capacity and filename. The kernel
then checks full source identity against the original entry judgment. -/
namespace QueueWorkers
open Theseus Theseus.Library Theseus.Library.Concurrent

structure Input where
  file : String
  capacity : Nat
  first : List FIFO.Op
  second : List FIFO.Op

def Input.ops (a : Input) (t : Bool) := if t then a.second else a.first
def Input.cfg (a : Input) := FIFO.config a.file a.capacity a.ops

def source (s : String) : String :=
  let chars := s.toList.reverse
  let tail := ((chars.dropWhile (· != ':')).drop 1)
  String.ofList (((tail.dropWhile (· != ':')).drop 1).reverse)

def parse (p : Program) : Except (List String) Input := do
  let main ← Framework.definition p "main"
  let .block (.seq [.arrayDecl storage init] :: _) := main.fn.body
    | throw ["expected automatic queue storage in main"]
  let .array .int n := storage.ty
    | throw [init.info.atLoc, "expected an integer array"]
  let some first := FIFO.extract p false
    | throw ["cannot extract first worker from", FIFO.workerName false]
  let some second := FIFO.extract p true
    | throw ["cannot extract second worker from", FIFO.workerName true]
  return ⟨source init.info.atLoc,n,first,second⟩

private instance (x : Int) : Decidable (Logic.Fits x) := by
  unfold Logic.Fits
  infer_instance

def allowed : FIFO.Op → Bool
  | .push x => decide (Logic.Fits x)
  | .pop => true

theorem valid {op : FIFO.Op} (h : allowed op = true) : FIFO.valid op := by
  cases op
  · unfold FIFO.valid; exact of_decide_eq_true h
  · trivial

structure Checked (p : Program) where
  input : Input
  selected : parse p = .ok input
  entry : FIFO.Entry p input.cfg input.ops
  capacity : 0 < input.capacity ∧ input.capacity ≤ 2^30
  operations : ∀ t, (input.ops t).all allowed = true
  room : input.cfg.cost + 2 * remaining (FIFO.source input.cfg input.ops).workers + 1 ≤ 2^31

variable {p : Program} {V : Queue.View}

def Checked.Correct (w : Checked p) (V : Queue.View) :=
  Verified p (FIFO.source w.input.cfg w.input.ops) (FIFO.model w.input.capacity)
    (FIFO.resources w.input.cfg V) (FIFO.Result w.input.capacity)

theorem Checked.admissible (w : Checked p) : ∀ t op, op ∈ w.input.ops t → FIFO.valid op := by
  intro t op mem
  exact valid (List.all_eq_true.mp (w.operations t) op mem)

theorem Checked.prove (w : Checked p) (spec : Queue.CertifiedSpec p V) :
    w.Correct V :=
  FIFO.verify w.entry (FIFO.config_valid w.capacity.1 w.capacity.2) w.admissible w.room spec

macro "cpp_queue_workers% " p:term:arg : term =>
  `((⟨cpp_select% (parse $p), rfl,
      by constructor
         · rfl
         · rfl
         · constructor <;> rfl
         · intro pop; cases pop <;> rfl
         · intro t; cases t <;> rfl
         · intro t; cases t <;> rfl
         · intro t; cases t <;> rfl
         · decide +kernel
         · decide +kernel
         · rfl
         · rfl,
      by decide +kernel,
      by intro t; cases t <;> decide +kernel,
      by decide +kernel⟩ : Checked $p))

open Lean Meta Elab Tactic Theseus.Framework in
@[tactic Theseus.Framework.cppClient] def caller : Tactic := fun _ => focus do
  withMainContext do
    let_expr Checked.Correct p w v := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
    let need ← mkAppM ``Queue.CertifiedSpec #[p,v]
    let mut found := #[]
    for h in ← getLCtx do
      if h.isImplementationDetail || !h.type.isAppOf ``Queue.CertifiedSpec then continue
      if ← isDefEq h.type need then found := found.push h.toExpr
    let file ← whnf (← mkAppM ``Input.file #[← mkAppM ``Checked.input #[w]])
    if found.isEmpty then throwError "{file}: missing certified queue contract"
    let #[spec] := found | throwError "{file}: ambiguous certified queue contracts"
    let proof ← mkAppM ``Checked.prove #[w,spec]
    closeMainGoalUsing `cpp_client fun _ _ => pure proof

#print axioms valid
#print axioms Checked.admissible
#print axioms Checked.prove
end QueueWorkers
