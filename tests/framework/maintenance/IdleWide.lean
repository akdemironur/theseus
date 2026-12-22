import IdleBody

namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open OwnerDestroy (dropB)

variable {m : Memory} {p : Program} {s : Site} {q : Unique.Point} {k : Code} {vs : Stack}
  {i : Info} {j : Nat} {ss : List Stmt} {l : Labels} {stack : Stack} {order : List Nat}

theorem idleDestroy (selected : Idle.Selected p) (h : Ready (adopted m q) (temp m) q)
    (room : m.blocks.size + 6 ≤ 2^31) :
    Segment p (.live (.destroy dropB.call.key (.loc (temp m).loc) :: .expire :: k) vs (adopted m q))
      (.live k vs (Method.padded m 6)) [.entered ⟨(temp m).loc,0,dropB.call.key⟩] := by
  have entry := (direct h).destroy (name := dropB.call.key) (code := Idle.action.body)
    (k := .expire :: k) (vs := vs) rfl rfl rfl dropB.nonemptyKey selected (by rw [adopted_size]; omega)
  refine entry.trans (w := []) ?_
  refine (Idle.emptyBody (during (adopted m q) (temp m)) (temp m).loc).trans ?_
  rw [ending,Method.padded_add]
  exact (teardown _ _).trans (To.step rfl rfl (expire _))

def idleOutput (m : Memory) (s : Site) (q : Unique.Point) := Method.padded (set m s q none) 8

theorem Checked.idle (src : Checked p l ss)
    (selected : Idle.Selected p) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (idleOutput m s q)) (Replay.word m) := by
  unfold Replay.word
  rw [← event m s q]
  refine (src.pending h args ordinary room).trans ?_
  refine (idleDestroy selected (retiring h) (by rw [cleared_size]; omega)).trans ?_
  exact Idle.resume _ ⟨s.id,s.root,s.member⟩ "d4" 6 ss

theorem retained (h : Ready m s (some j)) :
    Unique.Target (idleOutput m s (some j)) (some j) ∧
    (idleOutput m s (some j)).blocks[j]? ≠ some none := by
  have ne : s.field.block ≠ j := fun e => h.outside rfl (.inr (.inl e.symm))
  exact Idle.live h.target (after := set m s (some j) none) (by simp [set,put,ne]) 8

theorem changedOutput (h : Ready m s (some j)) :
    idleOutput m s (some j) ≠ output m s (some j) none 8 := by
  intro same
  have ne : s.field.block ≠ j := fun e => h.outside rfl (.inr (.inl e.symm))
  apply (retained h).2
  rw [same]
  have lt := Unique.Target.bound h.target
  have bound : j < (set (Unique.dispose m (some j)) s (some j) none).blocks.size := by
    simpa [set,put,Unique.dispose_size] using lt
  refine (Object.holes_at bound 8).trans ?_
  simpa [set,put,ne] using h.target.disposed rfl

#print axioms idleDestroy
#print axioms Checked.idle
#print axioms retained
#print axioms changedOutput
end OwnerReset.Wide
