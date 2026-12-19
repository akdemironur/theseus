import Theseus.Framework.FailedScope

namespace Theseus.Framework.Failure
open Logic RollbackTrace

variable {p : Program} {m mid out : Memory} {xs : List Ticket}
    {a x : Addr} {b : Block} {g : Nat} {i : Info}

/-- The receiver and exception barriers are checked against the actual
selected definition. The body must finish normally while unwinding. -/
theorem Retire.explicit (f : Definition p)
    (present : m.blocks[a.block]? = some (some b))
    (live : b.phase = .live) (generation : b.generation = g)
    (_dtor : b.destructor = some f.key)
    (named : f.key.isEmpty = false) (notMain : f.key != "main")
    (launch : ∀ k vs, autoDestroy p f.key (.loc a) k vs m =
      .live (.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
        (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k)) vs (destroying m a b))
    (body : Exec p f.fn.body (destroying m a b) mid)
    (quiet : mid.actions = []) (leaf : mid.leave.memberActions (.loc a) = [])
    (rest : Retire p xs (mid.leave.finishDestruction (.loc a)) out) :
    Retire p (⟨a,g,f.key⟩ :: xs) m out := by
  subst g
  exact .cons (Dispose.explicit f present live named notMain launch body quiet .nil leaf) rest

/-- Assign through the designated field while the receiver is destroying.
No surviving slot is supplied by the caller as a post-state. -/
theorem overwrite {lhs rhs : Expr} {old z : Int}
    (value : Source.Reads p (Source.Access m.enter) rhs z)
    (dest : Eval p lhs m.enter (.loc x) m.enter)
    (valid : HasInt m.enter x b old) :
    Exec p (.seq [.block [.eval (.binary i "=" lhs rhs)]]) m
      (putInt m.enter x b z).leave := by
  refine ExecList.braced (.cons (Exec.discard (Eval.assign
    (value _ (fun _ _ h => h)) dest valid)) .nil) rfl

end Theseus.Framework.Failure
