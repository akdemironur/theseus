import Theseus.Logic.Segment

namespace Theseus.Logic
open RollbackTrace

/-- A finite prefix either leaves a residual proof up to the same cut,
or it already contains the cut followed by a prefix of the caller. -/
theorem Segment.prefix {p : Program} {s t u : State} {v w : List Event}
    (h : Segment p s t w) (run : Walk p .all s v u) :
    (∃ rest, w = v ++ rest ∧ Segment p u t rest) ∨
    (Walk p .all s w t ∧ ∃ rest, v = w ++ rest ∧ Walk p .all t rest u) := by
  induction h generalizing v with
  | refl => exact .inr ⟨.refl,v,rfl,run⟩
  | next obs advance ih =>
    cases run with
    | refl => exact .inl ⟨_,rfl,.next obs advance⟩
    | cons step rest =>
      rcases ih _ step rest with ⟨tail,eq,last⟩ | ⟨part,tail,eq,last⟩
      · exact .inl ⟨tail,by rw [obs _ step,eq,List.append_assoc],last⟩
      · rw [← obs _ step]
        exact .inr ⟨.cons step part,tail,by rw [eq,List.append_assoc],last⟩

/-- Split any supplied completion at a proved cut. No completion is
assumed by Segment itself. -/
theorem Segment.factor {p : Program} {s t : State} {v w : List Event} {o : Outcome}
    (h : Segment p s t w) (run : Walk p .all s v (.final o)) :
    Walk p .all s w t ∧ ∃ rest, v = w ++ rest ∧ Walk p .all t rest (.final o) := by
  induction h generalizing v with
  | refl => exact ⟨.refl,v,rfl,run⟩
  | next obs _ ih =>
    cases run with
    | cons step rest =>
      obtain ⟨part, tail, rfl, last⟩ := ih _ step rest
      rw [← obs _ step]
      exact ⟨.cons step part,tail,(List.append_assoc ..).symm,last⟩

end Theseus.Logic
