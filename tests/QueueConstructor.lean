import Theseus.Library.Queue.Constructor
import Theseus.Library.Queue.Links

/-! Constructor checks at a one-element subrange of a larger allocation. -/
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Queue
open Theseus.Library.Circular

private def buffer : Block :=
  {storage := .auto, ty := some .int, size := 3, fill := .num 0, cells := ∅}

private def f : Fresh :=
  ⟨#[none,some buffer],"object",{names := [("cell",⟨1,1⟩)],owned := [1]},[{}],⟨1,1⟩⟩

private theorem within : Range f.before f.base 1 :=
  ⟨by decide,⟨buffer,rfl,rfl,rfl,by decide⟩,rfl⟩

private def i : Info := ⟨ty,.prvalue,"test"⟩
private def e : Expr :=
  .unary ⟨.ptr .int,.prvalue,"test"⟩ "&" false (.var ⟨.int,.lvalue,"test"⟩ "cell")
private def cap : Expr := .lit ⟨.int,.prvalue,"test"⟩ 1

private theorem construct {p : Program} (link : Header.Linked library p) :
    Exec p (f.stmt i e cap) f.before (f.after 1) := by
  refine Fresh.exec link rfl ?_ Eval.lit within (by decide)
  intro k vs
  exact To.step rfl rfl ((Eval.var (x := "cell") (v := .loc f.base)
    (i := ⟨.int,.lvalue,"test"⟩) (m := f.destination) rfl _ _).trans (Segment.one rfl rfl))

example : Exec clientA (f.stmt i e cap) f.before (f.after 1) := construct linkA
example : Exec clientB (f.stmt i e cap) f.before (f.after 1) := construct linkB

example : Ready (f.after 1) f.site (Buffer.borrow [0] 1) := Fresh.ready within [0]
example : (f.after 1).blocks[1]? = some (some buffer) := (f.constructed 1).prior 1 (by decide)
example : (f.after 1).blocks[9]? = some none := (f.constructed 1).retired 9 (by decide) (by decide)

example : ¬ Range f.before f.base 3 := by
  intro bad
  obtain ⟨b,h,_,_,large⟩ := bad.allocated
  have eq : some (some buffer) = some (some b) := h
  cases Option.some.inj (Option.some.inj eq)
  exact (by decide : ¬ (1+3 ≤ 3)) large
