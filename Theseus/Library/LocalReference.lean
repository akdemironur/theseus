import Theseus.Logic.ReturnRules

/-! An automatic reference declaration with an ordinary glvalue
initializer. Binding adds a name and neither allocates storage nor
schedules destruction of the referent. -/
namespace Theseus.Library.LocalReference
open Logic

def named (s : Scope) (id : String) (a : Addr) : Scope :=
  {s with names := (id,a) :: s.names}

def alias (m : Memory) (s : Scope) (rest : List Scope) (id : String) (a : Addr) : Memory :=
  ⟨m.blocks,named s id a :: rest⟩

variable {m mid : Memory} {sc : Scope} {rest : List Scope} {p : Program}
  {e : Expr} {a : Addr} {b : Block} {id : String} {t : Ty}

theorem runtime (scopes : mid.scopes = sc :: rest) (rt : mid.constantFloor = none) :
    (alias mid sc rest id a).constantFloor = none := by
  rw [Memory.constantFloor,scopes] at rt
  exact rt

theorem lookup : (alias mid sc rest id a).lookup id = .ok (.loc a) := by
  simp [Memory.lookup,alias,named,List.lookup]
  rfl

theorem declare (eval : Eval p e m (.loc a) mid) (scopes : mid.scopes = sc :: rest)
    (present : mid.element a = .ok b)
    (simple : ∀ k vs, referenceCode ⟨id,t,true⟩ e k vs m =
      .live (.eval e :: .bind e.info ⟨id,t,true⟩ :: k) vs m) :
    Exec p (.seq [.decl ⟨id,t,true⟩ e]) m (alias mid sc rest id a) := by
  have bind : mid.bind id true (.loc a) = .ok (alias mid sc rest id a) := by
    simp [Memory.bind,present,Bind.bind,Except.bind]
    cases mid
    simp only at scopes
    subst_vars
    rfl
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval e :: .bind e.info ⟨id,t,true⟩ :: k) vs m)
    (congrArg (fun x => [x]) (simple k vs)) rfl ?_
  refine (eval _ _).trans (Segment.one ?_ rfl)
  change [Theseus.declare e.info ⟨id,t,true⟩ k (.loc a :: vs) mid] = _
  simp [Theseus.declare,checked,pop,bindParam,bind,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Theseus.Library.LocalReference
