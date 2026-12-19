import Theseus.Library.Concurrent.FifoEntry

/-! Argument order and scoped release at the interpreter boundary. Stable
reference bindings, a copied scalar parameter and the original lvalue
output give the same formal argument stack in every operand order. -/
namespace Theseus.Library.Concurrent.FIFO
open Logic Logic.Indexed

variable {p : Program} {cfg : Setup.Config} {V : Queue.View} {m : Memory}
  {ops : Bool → List Op} {op : Op} {t : Bool} {row j : Nat} {a b : Expr}
  {x y : Value} {i : Info} {name : String}

theorem lookup_command (found : (ops t)[j]? = some op) (cfg : Setup.Config) :
    (statements cfg t row (ops t))[j]? = some (command cfg t (row+j) op) := by
  generalize ops t = script at *
  induction script generalizing row j with
  | nil => simp at found
  | cons first tail ih =>
    cases j with
    | zero => simp at found; simp [statements,found]
    | succ k =>
      simp at found
      simpa [statements,Nat.add_assoc,Nat.add_comm 1] using ih (row:=row+1) found

theorem Entry.command_at (entry : Entry p cfg ops) (found : (ops t)[j]? = some op) :
    ∃ f ss, p.funcs.find? (·.name == workerName t) = some f ∧ f.body = .block ss ∧
      ss[j]? = some (command cfg t (workerRow ops t + j) op) :=
  ⟨_,_,entry.workers t,rfl,lookup_command found cfg⟩

/-- The actual first step selects the operand order. Each resulting
state has a segment to an invocation with these gathered arguments,
unchanged underlying memory and the original continuation stack. -/
def Gathers (p : Program) (m : Memory) (expr : Expr) (i : Info) (name : String)
    (args : Stack) :=
  ∀ k vs next, Step p .all (.live (.eval expr :: k) vs m) next →
    ∃ order stack, To p next (.live (.invoke i name order :: k) stack m) ∧
      gather order stack = (args,vs)

theorem gather2 (first : Eval p a m x m) (second : Eval p b m y m) :
    Gathers p m (.call i name [a,b]) i name [x,y] := by
  intro k vs next step
  have all : ∀ es, es.Perm [a,b].zipIdx →
      ∃ order stack, To p (.live (callCode i name es ++ k) vs m)
        (.live (.invoke i name order :: k) stack m) ∧ gather order stack = ([x,y],vs) := by
    intro es perm
    have mem := mem_permutations_iff.mpr perm
    change es ∈ [[(a,0),(b,1)],[(b,1),(a,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨[0,1],y :: x :: vs,(first _ _).trans (second _ _),rfl⟩
    · exact ⟨[1,0],x :: y :: vs,(second _ _).trans (first _ _),rfl⟩
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

theorem launch (ctx : Setup.Ctx cfg V m) (t : Bool) :
    ∃ e i, startStmt cfg t = .eval e ∧
      Gathers p m e i (startName t) [.loc cfg.site.loc,.loc (cfg.out t)] := by
  cases t
  · exact ⟨_,_,rfl,gather2 (.var ctx.receiver) (.var ctx.output)⟩
  · exact ⟨_,_,rfl,gather2 (.var ctx.receiver) (.var ctx.other)⟩

def value (cfg : Setup.Config) (t : Bool) : Op → Value
  | .push z => .num z
  | .pop => .loc (cfg.out t)

theorem worker_arguments (queue : m.lookup (workerFormals t).queue = .ok (.loc cfg.site.loc))
    (output : m.lookup (workerFormals t).arg = .ok (.loc (cfg.out t))) (fit : valid op) :
    ∃ e i, command cfg t row op = .eval e ∧
      Gathers p m e i (wrapperName op.byRef) [.loc cfg.site.loc,value cfg t op] := by
  cases op with
  | push v => exact ⟨_,_,rfl,gather2 (.var queue) (Queue.Client.evalLiteral fit)⟩
  | pop => exact ⟨_,_,rfl,gather2 (.var queue) (.var output)⟩

def Formal (cfg : Setup.Config) (t : Bool) (m : Memory) : Op → Prop
  | .push z => ∃ addr block g, m.lookup (wrapperFormals false).arg = .ok (.loc addr) ∧
      Slot m addr block g .int .live (.num z)
  | .pop => m.lookup (wrapperFormals true).arg = .ok (.loc (cfg.out t))

theorem wrapper_arguments (live : V.live cfg.site cfg.n m)
    (queue : m.lookup (wrapperFormals op.byRef).queue = .ok (.loc cfg.site.loc))
    (formal : Formal cfg t m op) :
    Gathers p m (guardedCall cfg op.byRef) (info cfg op) (methodName op.byRef)
      [.ptr cfg.site.loc,value cfg t op] := by
  cases op with
  | push z =>
    obtain ⟨addr,block,g,binding,slot⟩ := formal
    exact gather2 (Object.addressOf (.var queue) (V.address live))
      (Indexed.eval_read (.var binding) slot (by intro h; cases h))
  | pop =>
    exact gather2 (Object.addressOf (.var queue) (V.address live)) (.var formal)

/-- Normalizing the operand order retains the exact deep-embedding
invocation. All array, field, stack and return steps follow that invocation. -/
theorem enter_order {order : List Nat} {stack : Stack}
    (gathered : gather order stack = ([.ptr cfg.site.loc,value cfg t op],[])) :
    invoke p (info cfg op) (methodName op.byRef) order [] stack m =
      invoke p (info cfg op) (methodName op.byRef) [0,1] []
        [value cfg t op,.ptr cfg.site.loc] m := by
  unfold invoke
  rw [gathered]
  rfl

theorem enter_eq :
    enter cfg t op m = .live [.invoke (info cfg op) (methodName op.byRef) [0,1]]
      [value cfg t op,.ptr cfg.site.loc] m := by
  cases op <;> rfl

theorem guard_cleanup {s : Scope} {rest : List Scope} {block : Block}
    (scope : m.scopes = Memory.schedule s ⟨j,0⟩ Guard.dtorName :: rest)
    (alone : s.exits = []) (present : m.blocks[j]? = some (some block))
    (active : block.phase = .live) :
    m.actions = [(Guard.dtorName,.loc ⟨j,0⟩)] := by
  have same : (Value.loc ⟨j,0⟩ == Value.loc ⟨j,0⟩) = true := by
    change (j == j && 0 == 0) = true
    simp
  simp [Memory.actions,scope,Memory.schedule,alone,present,active,
    show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,same]

end Theseus.Library.Concurrent.FIFO
