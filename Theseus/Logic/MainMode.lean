import Theseus.Logic.Caller

namespace Theseus.Logic.Source

macro "cpp_main" : tactic => `(tactic| refine Main.begin rfl ?_)
macro "cpp_local " x:ident : tactic =>
  `(tactic| (refine Main.declare rfl rfl ?_; intro $x:ident))

macro "cpp_use " spec:term " framing " f:term " as " rep:term : tactic =>
  `(tactic| refine Main.callFrame $spec $f $rep rfl rfl
      ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
      ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) rfl ?_)

macro "cpp_use " spec:term " framing " f:term : tactic =>
  `(tactic| cpp_use $spec framing $f as (point_represents _))

macro "cpp_use " spec:term : tactic =>
  `(tactic| first
    | refine Main.call $spec rfl rfl
        ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    | refine Resume.call $spec (by rfl) rfl rfl rfl
        ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl ?_)

macro "cpp_recover " h:ident : tactic =>
  `(tactic| (apply Resume.finish; intro $h:ident))

macro "cpp_finish" : tactic =>
  `(tactic| (first | cpp_recover kept | apply Main.finish | skip
             repeat refine Finish.declare rfl rfl ?_
             apply Finish.ret
             focus
               repeat' first
                 | exact Reads.kept kept rfl
                 | cpp_read_step
             all_goals first | rfl | (unfold Fits; decide) | cpp_range))

end Theseus.Logic.Source
