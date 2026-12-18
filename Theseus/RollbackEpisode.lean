import Theseus.RollbackBody

namespace Theseus.RollbackTrace

/-- A nonthrowing destructor has one extra barrier after its subobjects. -/
def gated (barrier : Bool) (tail : Code) : Code :=
  if barrier then .barrier :: tail else tail

/-- A local description of the supported rollback episodes, by the actual
control instructions encountered. No completion list, target generation
or expected observation is an input. The return case retains the continuation
of a real invocation. The escape case stops at the *source* of the second
throw, before applying the exception semantics. -/
inductive Episode (p : Program) (mode : Policy) (held : Nat → Prop)
    (parent : Addr) (old : ExceptionObject) (tail : Code) :
    Code → Stack → Memory → Option Memory → Prop where
  | finish : Episode p mode held parent old tail
      (.endObject (.loc parent) :: .propagate old :: tail) vs m
      (some (m.finishDestruction (.loc parent)))
  | next :
      Call p mode held d a k vs m start ws called →
      Body p mode held start ws called
        (.destroyMembers (.loc a) :: gated barrier k) vs returned →
      Episode p mode held parent old tail k vs
        (returned.finishDestruction (.loc a)) result →
      Episode p mode held parent old tail (.destroy d (.loc a) :: k) vs m result
  | escape :
      Call p mode held d a k vs m start ws called →
      Body p mode held start ws called (.throwValue i ty :: pending) stack atThrow →
      ThrowValue i pending atThrow ty stack (.live (.propagate ex :: pending) rest raised) →
      EscapesCleanup ex pending →
      Episode p mode held parent old tail (.destroy d (.loc a) :: k) vs m none

def endpoint (old : ExceptionObject) (tail : Code) (vs : Stack) : Option Memory → State
  | some m => .live (.propagate old :: tail) vs m
  | none => .final (.terminated "exception escaped cleanup during unwinding")

end Theseus.RollbackTrace
