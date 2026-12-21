import Theseus.Framework.LowerProof

namespace Theseus.Framework.Lower

/-- Count actual applications of the prefix increment, including an
application that faults. Scheduling it does not yet count. -/
def ticks : Pending → Nat
  | .inc _ :: _ => 1
  | _ => 0

/-- No terminal stuttering. A path shorter than the requested prefix
length returns none. This evaluator picks a comparison order at each
step. The generic simulation also allows the order to vary. -/
def travel (ord : Order) : Nat → Config → Option (Nat × Config)
  | 0, s => some (0,s)
  | _+1, .final _ => none
  | n+1, .live pc vs m => do
    let (count,out) ← travel ord n (next ord pc vs m)
    return (ticks pc + count,out)

theorem travel_path {ord : Order} {s t : Config} {n count : Nat}
    (trace : travel ord n s = some (count,t)) : Prefix n s t := by
  induction n generalizing s count with
  | zero => cases trace; exact .refl
  | succ n ih =>
    cases s with
    | final => contradiction
    | live pc vs m =>
      cases h : travel ord n (next ord pc vs m) with
      | none => simp [travel,h] at trace
      | some pair =>
        cases pair with
        | mk c u =>
          simp [travel,h] at trace
          exact .cons (.take ord) (ih (trace.2 ▸ h))

def continuePoint (l : Cycle) (k : Pending) (vs : Stack) (m : Memory) : Config :=
  .live (.perform .cont :: .leave :: (afterBypass l ++ .leave :: .again l :: k)) vs m

def retest (l : Cycle) (k : Pending) (vs : Stack) (out : Memory) : Config :=
  .live (.compare l.test :: .decideLoop l :: k) vs out

/-- A continue in the conditional leaves both the conditional and
iteration scopes before reading the induction variable. The successful
path increments exactly once and restarts the test. -/
theorem continue_once (ord : Order) (l : Cycle) (k : Pending) (vs : Stack) (m out : Memory)
    (addr v : Value) (read : m.leave.leave.lookup l.tick.lhs.decl.id = .ok addr)
    (inc : unaryOp m.leave.leave .int "++" false addr = .ok (out,v)) :
    travel ord 13 (continuePoint l k vs m) = some (1,retest l k vs out) := by
  have bypass : exitPath .cont (afterBypass l ++ .leave :: .again l :: k) =
      .leave :: .resume .cont :: .again l :: k := by
    unfold afterBypass
    cases l.update <;> rfl
  simp only [continuePoint, travel, next, runCmd, exitPath, bypass, ticks,
    read, push, inc, storeResult, List.tail_cons, retest]
  simp

def returnPoint (f : Fn) (m : Memory) : Config :=
  .live [.perform (.ret f.loop.result), .leave, .leave, .again f.loop, .leave,
    .perform (.ret f.fallback), .leave, .frame f.key] [] m

/-- Evaluate the return operand before leaving the branch, iteration,
loop, function body and parameter scopes. The value remains on the stack
as all five scopes retire. No increment executes on this transfer. -/
theorem return_skips (ord : Order) (f : Fn) (m : Memory) (site : String) (r : Ref)
    (addr v : Value) (operand : f.loop.result = .load site (.localInt r))
    (read : m.lookup r.decl.id = .ok addr) (load : m.load addr = .ok v) :
    travel ord 19 (returnPoint f m) =
      some (0,.live [] [v] m.leave.leave.leave.leave.leave) := by
  simp only [returnPoint,operand,travel,next,runCmd,ticks,exitPath,read,load,push]
  simp


inductive Mark where
  | bypass | returning | retest | increment
  | normal (v : Int) | fault (f : Fault)
  | other
  deriving DecidableEq

def mark : Config → Mark
  | .live (.perform .cont :: _) _ _ => .bypass
  | .live (.perform (.ret _) :: _) _ _ => .returning
  | .live (.compare _ :: .decideLoop _ :: _) _ _ => .retest
  | .live (.inc _ :: _) _ _ => .increment
  | .final (.normal v) => .normal v
  | .final (.fault f) => .fault f
  | _ => .other

def snapshot (ord : Order) (n : Nat) (s : Config) : Option (Nat × Mark) :=
  (travel ord n s).map fun (count,t) => (count,mark t)

theorem snapshot_path {ord : Order} {s : Config} {n count : Nat} {k : Mark}
    (h : snapshot ord n s = some (count,k)) :
    ∃ t, Prefix n s t ∧ travel ord n s = some (count,t) ∧ mark t = k := by
  unfold snapshot at h
  obtain ⟨⟨c,t⟩,trace,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨t,travel_path trace,trace,rfl⟩

theorem normal_path {ord : Order} {s : Config} {n count : Nat} {v : Int}
    (h : snapshot ord n s = some (count,.normal v)) : Prefix n s (.final (.normal v)) := by
  obtain ⟨t,path,_,e⟩ := snapshot_path h
  unfold mark at e
  split at e <;> try contradiction
  cases e
  exact path

end Theseus.Framework.Lower
