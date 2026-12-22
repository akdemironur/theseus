import IdleBody

namespace OwnerReset.Idle
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open OwnerDestroy

variable {m : Memory} {p : Program} {s : Unique.Site} {q : Unique.Point} {k : Code} {vs : Stack}
  {i : Info} {j : Nat} {ss : List Stmt} {l : Relocated.Labels} {stack : Stack} {order : List Nat}

def spent (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  OneField.retired (after m s none) (OwnerDestroy.cell s) (.ptr .int) (Unique.ptr q)

theorem members (h : Ready m s q) :
    To p (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s none))
      (.live k vs (spent m s q)) := by
  have root : (after m s none).blocks[s.root]? = some (some ((OwnerDestroy.cell s).header .destroying)) :=
    (after_old (Nat.lt_trans h.before h.bound) (by simp)).trans h.active.present
  have field : (after m s none).blocks[s.member]? = some (some (s.image q)) := by
    rw [after_old h.bound (by simp)]
    simp only [during,OneField.ending,OneField.replace,OwnerDestroy.cell,
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.before)]
    exact h.field.present
  exact (OneField.teardown (s := OwnerDestroy.cell s) (t := .ptr .int) (v := Unique.ptr q)
    h.before root field rfl).trans (Segment.one rfl rfl)

/-- Retiring the local root and its member does not retire the pointee. -/
theorem localOnly (h : Ready (adopted m q) (temp m) q) :
    Unique.Destroyed (temp m) none (adopted m none) (spent (adopted m q) (temp m) q) := by
  let a := adopted m q
  let s := temp m
  have le : s.root < s.member := h.before
  have lt : s.member < a.blocks.size := h.bound
  have same : (adopted m none).blocks.size = a.blocks.size := by simp [a,adopted_size]
  have old : ∀ j, ¬ s.ownsBlock j →
      (spent a s q).blocks[j]? = (after a s none).blocks[j]? := by
    intro j ne
    have x : s.root ≠ j := fun eq => ne (.inl eq.symm)
    have y : s.member ≠ j := fun eq => ne (.inr eq.symm)
    simp [spent,OneField.retired,OneField.replace,OwnerDestroy.cell,x,y]
  change Unique.Destroyed s none (adopted m none) (spent a s q)
  have scopes : (spent a s q).scopes = a.scopes := rfl
  have runtime : (spent a s q).constantFloor = none := by
    simpa [Memory.constantFloor,scopes,a] using h.field.runtime
  refine ⟨rfl,runtime,?_,?_,?_,?_⟩
  · simp [spent,OneField.retired,OneField.replace,after_size,same]
  · rw [same,old _ (by unfold Unique.Site.ownsBlock; omega)]
    simp only [after,Method.padded,Object.holes,Array.getElem?_push,dispose_size,during_size,↓reduceIte]
  · rintro j ((rfl|rfl)|impossible)
    · simp [spent,OneField.retired,OneField.replace,OwnerDestroy.cell,after_size,Ne.symm (Nat.ne_of_lt le),
        show s.root < a.blocks.size + 1 by omega]
    · simp [spent,OneField.retired,OneField.replace,OwnerDestroy.cell,after_size,
        show s.member < a.blocks.size + 1 by omega]
    · cases impossible
  · intro j bound ne
    rw [same] at bound
    have x : s.root ≠ j := fun eq => ne (.inl (.inl eq.symm))
    have y : s.member ≠ j := fun eq => ne (.inl (.inr eq.symm))
    rw [old j (fun own => ne (.inl own)),after_old bound (by simp)]
    simp only [during,OneField.ending,OneField.replace,OwnerDestroy.cell,Array.getElem?_setIfInBounds_ne x]
    have sz : a.blocks.size = m.blocks.size + 4 := adopted_size _ _
    by_cases prev : j < m.blocks.size
    · exact (adopted_prior prev).trans (adopted_prior prev).symm
    change m.blocks.size ≠ j at x
    change m.blocks.size+1 ≠ j at y
    simp [a,adopted,Object.holes,Array.getElem?_push,Ne.symm x,Ne.symm y]

theorem destroy (selected : Selected p) (h : Ready (adopted m q) (temp m) q)
    (room : (adopted m q).blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dropB.call.key (.loc (temp m).loc) :: .expire :: k) vs (adopted m q))
      (.live k vs (Method.padded m 5)) [.entered ⟨(temp m).loc,0,dropB.call.key⟩] := by
  have entry := OneField.enter (s := OwnerDestroy.cell (temp m)) (body := action.body)
    (k := .expire :: k) (vs := vs) selected dropB.nonemptyKey h.nz h.header h.field.runtime room
  refine entry.trans (w := []) ?_
  refine (emptyBody (during (adopted m q) (temp m)) (temp m).loc).trans ?_
  exact (members h).trans (expired (q := none) trivial (localOnly h))

def output (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  Method.padded (Unique.set m s q none) 7

theorem narrow (src : Relocated.Checked p l ss)
    (selected : Selected p) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    Segment p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (output m s q)) (Replay.word m) := by
  unfold Replay.word
  rw [← event m s q]
  refine (src.pending h args ordinary room).trans ?_
  refine (destroy selected (retiring h) (by rw [adopted_size,cleared_size]; omega)).trans ?_
  exact resume _ s "d3" 5 ss

theorem retained (h : Ready m s (some j)) :
    Unique.Target (output m s (some j)) (some j) ∧
    (output m s (some j)).blocks[j]? ≠ some none := by
  have ne : s.field.block ≠ j := fun e => h.outside rfl (.inr e.symm)
  exact live h.target (after := Unique.set m s (some j) none) (by simp [Unique.set,put,ne]) 7

theorem changedOutput (h : Ready m s (some j)) :
    output m s (some j) ≠ result m s (some j) := by
  intro same
  have ne : s.field.block ≠ j := fun e => h.outside rfl (.inr e.symm)
  apply (retained h).2
  rw [same]
  have lt := Unique.Target.bound h.target
  have bound : j < (updated m s (some j)).blocks.size := by
    simpa [updated,Unique.set,put,Unique.dispose_size] using lt
  refine (Object.holes_at bound 7).trans ?_
  simpa [updated,Unique.set,put,ne] using h.target.disposed rfl

#print axioms localOnly
#print axioms destroy
#print axioms narrow
#print axioms retained
#print axioms changedOutput
end OwnerReset.Idle
