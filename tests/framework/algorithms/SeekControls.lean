import SeekInstances

namespace Theseus.Tests.SeekSchema.Controls
open Framework Algorithm Applications.Seek Library Library.Search Logic Logic.Indexed

theorem outcomes :
    seek (7 : Int) [] = 0 ∧ seek (7 : Int) [2,7,7] = 1 ∧ seek (7 : Int) [2,3] = 2 ∧
    Mode.object.slots 7 [] = 6 ∧ Mode.object.slots 7 [2,7,7] = 11 ∧
    Mode.object.slots 7 [2,3] = 14 ∧ Mode.raw.slots 7 [2,3] = 2 := by decide

theorem noReadAtEnd {w : Window d} : ¬w.last < w.last := Nat.lt_irrefl _

theorem terminal {w : Window d} (m : Memory) (mode : Mode) (i : Nat)
    {v : Memory} (tested : Operations.Tested mode w.key (i,[]) m false v) :
    v.blocks.size = m.blocks.size + mode.extra 2 := by
  cases tested
  exact Method.padded_size

theorem noExtra {h : Hole} {p : Program} {m out : Memory} {v : Value}
    (ok : h.Run p m v out) : ¬({h with slots := h.slots + 1} : Hole).Run p m v out := by
  intro bad
  have e := bad.cost
  change out.blocks.size = m.blocks.size + (h.slots + 1) at e
  rw [ok.cost] at e
  omega

def sample := input .int4 .object
def changed (h : Hole) : Schema := {sample with holes := [h]}
def readHole := @currentHole (locations .int4) Selection.int4.template
  ((symbols .int4).locals .object) .object

theorem wrongAt (h : Hole)
    (bad : (Occurrence.Node.stmt sample.fn.body).atPath h.path ≠ some (.expr h.term)) :
    ¬ Algorithm.Checked library (changed h) :=
  fun yes => bad (yes.site h (.head _))

def omitArgs (e : Expr) : Expr := match e with
  | .call i k _ => .call i k []
  | t => t

theorem missingOperand :
    ¬ Algorithm.Checked library (changed {readHole with term := omitArgs readHole.term}) := by
  apply wrongAt
  intro eq
  have shape := congrArg (fun x => match x with
    | some (.expr (.call _ _ args)) => args.length
    | _ => 2) eq
  change 1 = 0 at shape
  contradiction

theorem changedDispatch :
    ¬ Algorithm.Checked library (changed {readHole with
      term := Source.current Selection.int4.template ((symbols .int4).locals .raw) .raw}) := by
  apply wrongAt
  intro eq
  have shape := congrArg (fun x => match x with
    | some (.expr (.call ..)) => true
    | _ => false) eq
  change true = false at shape
  contradiction

def alter (e : Expr) := match e with
  | .binary i _ a b => Expr.binary i "==" a b
  | x => x

def testHole := @comparison (locations .int4) Selection.int4.template
  ((symbols .int4).locals .object) .object

theorem comparisonChanged :
    ¬ Algorithm.Checked library (changed {testHole with term := alter testHole.term}) := by
  apply wrongAt
  intro eq
  have tag := congrArg (fun x => match x with
    | some (.expr (.binary _ op ..)) => op
    | _ => "") eq
  change "!=" = "==" at tag
  exact (by decide : "!=" ≠ "==") tag

def result := @observe (locations .int4) Selection.int4.template
  ((symbols .int4).locals .object) .object

def skipCast : Expr → Expr
  | .cast _ _ e => e
  | x => x

theorem resultChanged :
    ¬ Algorithm.Checked library (changed {result with term := skipCast result.term}) := by
  apply wrongAt
  intro eq
  have tag := congrArg (fun x => match x with
    | some (.expr (.cast _ op _)) => op
    | _ => "") eq
  change "NoOp" = "IntegralCast" at tag
  exact (by decide : "NoOp" ≠ "IntegralCast") tag

def captured (s : Schema) (p : Param) : Schema :=
  {s with locals := [([0,0],p),([1,0],p)]}

theorem capture (s : Schema) (p : Param) :
    ¬ Algorithm.Checked library (captured s p) := by
  intro yes
  have fresh := yes.fresh
  simp [captured,List.nodup_append] at fresh

def changedRecord (d : Template) : Record :=
  {Source.cursorRecord d with fields := [⟨d.keyField,d.ptr,false⟩]}

theorem fieldChanged : ¬ Algorithm.Checked library
    {sample with records := [changedRecord Selection.int4.template]} := by
  intro yes
  have field := yes.layout _ (.head _)
  have expected := (selectedAt .int4).cursor
  have eq := Option.some.inj (expected.symm.trans field)
  have tag := congrArg (fun r => r.fields.map (·.id)) eq
  exact (by decide : [Selection.int4.template.posField] ≠ [Selection.int4.template.keyField]) tag

end Theseus.Tests.SeekSchema.Controls
