import Theseus.Library.Mini.Creator
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

example : Constructor program concrete concretePlan := constructor linked

-- The plan can be any active automatic plan below the destination.
example {f : Fresh} {r : Plan} {e : Expr} {i : Info} (type : i.ty = ty)
    (live : PlanLayout f.before r) (input : Eval program e f.destination (.loc r.loc) f.destination)
    (room : f.bs.size + 6 ≤ 2^31) :
    ∃ out, Exec program (f.stmt i e) f.before out ∧ Created f out ∧
      Ready out f.site (Library.Mini.State.empty r) ∧ out.blocks[f.bs.size+5]? = some none :=
  ⟨_,Fresh.construct linked type live input room,f.created _ live.direct.runtime,Fresh.ready live,
    (f.created _ live.direct.runtime).retired⟩

-- Treating the receiver as still live after return contradicts the
-- concrete slot retirement. Consuming it cannot discharge a later call.
example {f : Fresh} {m : Memory} (post : Created f m) (b : Block) :
    m.blocks[f.bs.size+5]? ≠ some (some b) := by rw [post.retired]; simp

-- A different initializer list cannot be the imported constructor.
example : program.funcs.find? (·.name == ctorName) ≠
    some {Source.ctor with body := .seq [.fieldInit Source.count (.lit (Source.info "78:76") 1)]} := by
  rw [Source.ctor_def linked]
  intro impossible
  let count := fun (fn : Func) => match fn.body with
    | .seq ss => ss.length
    | _ => 0
  have bad : 5 = (1 : Nat) := congrArg count (Option.some.inj impossible)
  contradiction
