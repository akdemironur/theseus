import Theseus.Library.Search.CursorSlots
import Theseus.Applications.Seek.Pointers

/-! The two automatic cursor objects and their independent lifetimes. -/
namespace Theseus.Applications.Seek.Objects
open Library Library.Search
open Logic Logic.Indexed

variable [labels : Labels]
variable {d : Template} {w : Window d} {n : Names} {m : Memory} {i j count : Nat}
  {p : Program} {δ : Symbols} {k : Code} {vs : Stack}

export Library.Search.Objects (left right active localAt scope)

alias size := Library.Search.Objects.size
alias prior := Library.Search.Objects.prior
alias runtime := Library.Search.Objects.runtime
alias bound := Library.Search.Objects.bound
alias lhs := Library.Search.Objects.lhs
alias rhs := Library.Search.Objects.rhs
alias scopes := Library.Search.Objects.scopes
alias actions := Library.Search.Objects.actions
alias pop := Library.Search.Objects.pop
alias leave := Library.Search.Objects.leave

private theorem declare {f : Frame} {i h : Info} {a : Addr} {e : Expr} {tag : String}
    (checked : MatchesAt p d δ) (layout : Layout d) (nz : f.bs.size ≠ 0)
    (room : f.bs.size + 2 ≤ 2^31) (ty : i.ty = d.cursorTy)
    (arg : Eval p (.cast h tag e) (f.started d) (.ptr a) (f.started d)) :
    Exec p (Source.declare f.id d.cursorTy (.aggregate i .braces [.cast h tag e]))
      (f.site d).before (f.after d a) :=
  PointerAggregate.Frame.declare (p := p) (f := f.generic) (d := Frame.model d)
    checked.cursor (Frame.facts layout) nz room ty arg

theorem first (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Marked.init d n .object) (params w n m).enter
      ((left w n m).after d (w.owner.addr w.first)) := by
  let mid := (left w n m).started d
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    slot_lookup [mid,left,Frame.started,Frame.stage]
  have names : Bound w n mid := single fresh rfl
  exact declare (f := left w n m) checked layout nz
    (by change m.blocks.size + 2 ≤ _; omega) rfl (names.first cur _ _)

theorem second (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Marked.finish d n .object) ((left w n m).after d (w.owner.addr w.first))
      (active w n m w.first) := by
  let f := right w n m w.first
  let mid := f.started d
  have sz : f.bs.size = m.blocks.size+2 := by simp [f,right,left,Frame.after]
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    slot_lookup [mid,f,right,left,Frame.started,Frame.stage,Frame.after]
  have names : Bound w n mid := pair fresh rfl
  exact declare (f := f) checked layout (by omega) (by omega) rfl (names.last cur _ _)

theorem start (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    To p (.live (entry d n .object k) vs (params w n m).enter)
      (.live (testCode d n .object ++ tail d n .object k) vs (active w n m w.first)) :=
  (first checked layout fresh inputs space _ _).trans
    ((second checked layout fresh inputs space _ _).trans (Segment.one rfl rfl))

end Theseus.Applications.Seek.Objects
