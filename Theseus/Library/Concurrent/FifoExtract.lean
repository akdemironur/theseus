import Theseus.Library.Concurrent.FifoRefinement

/-! Read the scripts from the imported worker definitions. Decoding
determines the order and payloads. Entry additionally checks all types,
bindings, wrapper bodies, source locations and guard declarations. -/
namespace Theseus.Library.Concurrent.FIFO

def decode : Stmt → Option Op
  | .eval (.call _ fn [_,.lit _ x]) =>
    if fn = wrapperName false then some (.push x) else none
  | .eval (.call _ fn [_,.var _ _]) =>
    if fn = wrapperName true then some .pop else none
  | _ => none

def extract (p : Program) (t : Bool) : Option (List Op) := do
  let f ← p.funcs.find? (·.name == workerName t)
  let .block body := f.body | none
  body.mapM decode

variable {p : Program} {cfg : Setup.Config} {ops : Bool → List Op}
    {r : Resources (List Int)} {h : Log Op Answer} {es : List Race.Event} {u : State}

theorem recover (cfg : Setup.Config) (t : Bool) (row : Nat) (xs : List Op) :
    (statements cfg t row xs).mapM decode = some xs := by
  induction xs generalizing row with
  | nil => rfl
  | cons op os ih =>
    have head : decode (command cfg t row op) = some op := by cases op <;> rfl
    simp [statements,List.mapM_cons,head,ih]

theorem Entry.extracts (entry : Entry p cfg ops) (t : Bool) : extract p t = some (ops t) := by
  unfold extract
  rw [entry.workers t]
  exact recover cfg t _ _

theorem Entry.unique_scripts {cfg' : Setup.Config} {ops' : Bool → List Op}
    (entry : Entry p cfg ops) (other : Entry p cfg' ops') : ops = ops' := by
  funext t
  exact Option.some.inj ((entry.extracts t).symm.trans (other.extracts t))

theorem Entry.afterJoins (entry : Entry p cfg ops)
    (proof : Verified p (source cfg ops) (model cfg.n) r (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) (.finish h es u)) (t : Bool) :
    extract p t = some (h.filterMap (callFor t)) := by
  rw [(completed proof path).1,entry.extracts]

end Theseus.Library.Concurrent.FIFO
