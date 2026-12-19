import Theseus.Applications.Series.Run
import Theseus.Applications.MiniInput

/-! Extract the operation list and the observation from the native program.
The final entry proof covers the initial declarations, handler parameters,
operands and return expressions. -/
namespace Theseus.Applications.Series
open Framework Framework.Part Library Mini Mini.Caller Mini.History Logic

structure Request where
  file : File
  left : Int
  right : Int
  lines : List Line
  site : String
  probe : Option Probe

/-- Only the two literal values are read by this prologue. The remaining
fields witness side conditions of the shared setup and release rules. -/
def scenario (x y : Int) : Input := ⟨x,y,false,0,0,3,5,[]⟩
def Request.input (r : Request) := scenario r.left r.right

def readLine (s : Stmt) : Query Line := do
  let .attempt (.block [.eval (.call i fn args)]) [(some param,.block [])] := s
    | throw [statementSite s,"expected a method with one empty handler"]
  if fn == sizeName then return ⟨param.id,i.atLoc,.size⟩
  if fn == capacityName then return ⟨param.id,i.atLoc,.capacity⟩
  if fn == clearName then return ⟨param.id,i.atLoc,.clear⟩
  if fn == reserveName || fn == reserveMoveName then
    let [_,.lit loc n] := args | throw [i.atLoc,"expected constant reserve amount"]
    unless 0 ≤ n do throw [loc.atLoc,"expected a nonnegative amount"]
    return ⟨param.id,i.atLoc,.reserve (fn == reserveMoveName) n.toNat loc.atLoc⟩
  throw [i.atLoc,"no history contract registered for",fn]

def readTest (s : Stmt) : Query Probe := do
  let .branch (.cast i "IntegralToBoolean" (.call readInfo name _))
      (.block [.ret (some (.lit loc z))]) .skip := s
    | throw [statementSite s,"expected a guarded literal return"]
  unless name == sizeName do throw [readInfo.atLoc,"expected a size observation"]
  return ⟨⟨i.atLoc,loc.atLoc,z⟩,readInfo.atLoc⟩

def inspect (p : Program) : Query Request := do
  let actual ← block (← definition p "main").fn.body
  let decl ← MiniInput.readLocals actual
  let tail := actual.drop 7
  let .ret (some (.call i name _)) :: earlier := tail.reverse
    | throw ["expected a final observation"]
  unless name == capacityName do throw [i.atLoc,"expected a capacity observation"]
  let (probe,ops) ← match earlier with
    | (s@(.branch ..)) :: rest => do pure (some (← readTest s),rest.reverse)
    | _ => pure (none,earlier.reverse)
  let lines ← ops.mapM readLine
  let a :: b :: _ := lines
    | throw [i.atLoc,"expected two named handlers for the shared local setup"]
  let file ← MiniInput.readFile decl a.id b.id
    (fun g => prologue g (scenario decl.x decl.y) ++ pushes g ++ [save g]) (actual.take 7)
  return ⟨file,decl.x,decl.y,lines,i.atLoc,probe⟩

private instance (i : Int) : Decidable (Fits i) := by unfold Fits; infer_instance

def executeLine (l : Line) :=
  match l.action with
  | .reserve _ n _ => decide (Fits n)
  | _ => true

def accepts (r : Request) : Bool :=
  let g := r.file
  let a := r.input
  decide [g.plan,g.vector,g.lhs,g.rhs,g.keep,g.copyCode,g.moveCode].Nodup &&
    decide (Fits a.x ∧ Fits a.y ∧ Fits (2*a.y) ∧ Fits (a.x+2*a.y) ∧ Fits a.answer) &&
    r.lines.all executeLine && decide (demand r.lines.length + extra r.probe ≤ 2^31) &&
    decide (Fits (r.probe.map (·.guard.answer) |>.getD 0))

theorem inputs {r : Request} (ok : accepts r = true) :
    Valid r.file r.input ∧ (∀ l ∈ r.lines, l.valid) ∧
    demand r.lines.length + extra r.probe ≤ 2^31 ∧ admitted r.probe := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨⟨ok.1.1.1.1,ok.1.1.1.2,?_,?_,?_,?_,?_⟩,?_,ok.1.2,?_⟩
  · change (0 : Nat) < 2 ∧ 0 < 2; decide
  · change 2 < 3 ∧ 3 ≤ limit; decide
  · change 4 < 5 ∧ 5 ≤ limit; decide
  · intro _ h; cases h
  · change 512 + 2 * 0 ≤ 2^31; decide
  · intro l member
    have h := ok.1.1.2 l member
    cases l with
    | mk id site action =>
      cases action with
      | reserve move n loc => exact of_decide_eq_true (p := Fits n) h
      | size | capacity | clear => exact trivial
  · have fits := ok.2
    cases eq : r.probe with
    | none => exact trivial
    | some a => rw [eq] at fits; exact fits

end Theseus.Applications.Series
