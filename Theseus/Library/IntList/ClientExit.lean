import Theseus.Library.IntList.ClientStart

/-! At the early return, output destruction runs first. The second list
then exits before the first list. No block survives the enclosing scope. -/
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed

def expiry : Code := .expire :: ending
def unwind (s : Site) (k : Code) : Code := .destroy dtorName (.loc s.loc) :: k
def cleanup (r : Places) (f : File) : Code :=
  .destroy "" (.loc r.out) :: unwind (r.b f) (unwind (r.a f) expiry)

variable {p : Program} {V : View} {m out : Memory} {f : File} {r : Places}
  {xs ys : List Node} {answer : Int} {b : Block} {i j : Nat} {s t : Site}

theorem root (s : Site) (xs : List Node) : footprint s xs s.root :=
  .inl ⟨Nat.le_refl _,Nat.le_add_right _ _⟩

theorem Context.actions (c : Context V m f r xs ys)
    (present : m.blocks[r.result]? = some (some b)) :
    m.actions = [("",.loc r.out),(dtorName,.loc (r.b f).loc),(dtorName,.loc (r.a f).loc)] := by
  obtain ⟨one,left,phase₁⟩ := V.active c.pair.left
  obtain ⟨two,right,phase₂⟩ := V.active c.pair.right
  have ne : r.right ≠ r.result := by
    intro eq
    exact c.pair.other (eq ▸ root (r.b f) ys)
  have different : (Value.loc (r.b f).loc == Value.loc r.out) = false := by
    change (r.right == r.result && true) = false
    simp [ne]
  have same : ∀ d : Addr, (Value.loc d == Value.loc d) = true := by
    intro d
    change (d.block == d.block && d.index == d.index) = true
    simp
  have phase := (c.pair.simple present).2.2.1
  simp only [Places.a,Places.b,Site.loc,Places.out] at different left right ⊢
  simp [Memory.actions,c.scopes,Places.scope,Places.a,Places.b,Site.loc,Places.out,
    left,right,phase₁,phase₂,present,phase,
    show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,different,same]

theorem Context.exit (c : Context V m f r xs ys)
    (present : m.blocks[r.result]? = some (some b)) (nz : r.result ≠ 0) :
    To p (.live (.leave :: ending) [.num answer] m)
      (.live (unwind (r.b f) (unwind (r.a f) expiry)) [.num answer] (Dynamic.released m r.result)) := by
  refine To.step (u := .live (cleanup r f) [.num answer] m) ?_ rfl ?_
  · change [State.live (cleanupCode m ++ ending) [.num answer] m] = _
    rw [cleanupCode,c.actions present]
    rfl
  exact ScalarExit.destroy (c.pair.simple present) nz present

theorem released_frame (live : V.live m s xs) (outside : ¬footprint s xs j) (nz : j ≠ 0) :
    V.live (Dynamic.released m j) s xs :=
  V.frame live (fun _ own => Dynamic.released_other _ (by rintro rfl; exact outside own))
    ((Dynamic.released_other _ (Ne.symm nz)).trans (V.guard live)) (by change m.constantFloor = none; exact V.runtime live)

theorem released_cover (h : Pair V m j s t xs ys) (present : m.blocks[j]? = some (some b))
    {i : Nat} {c : Block} (live : (Dynamic.released m j).blocks[i]? = some (some c)) :
    footprint s xs i ∨ footprint t ys i := by
  have ne : i ≠ j := by
    rintro rfl
    rw [Dynamic.released_at present] at live
    cases live
  rw [Dynamic.released_other m ne] at live
  exact (h.cover i c live).imp_right (fun right => right.resolve_right (fun eq => ne eq.1))

theorem survivor (step : Destroyed t ys m out) (live : out.blocks[i]? = some (some b)) :
    m.blocks[i]? = some (some b) ∧ ¬footprint t ys i := by
  have away : ¬footprint t ys i := by intro mem; rw [step.expired _ mem] at live; cases live
  have prior : i < m.blocks.size := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [step.retired _ ge (Array.getElem?_eq_some_iff.mp live).choose] at live
    cases live
  exact ⟨(step.other i prior away).symm.trans live,away⟩

theorem exit_frame (live : V.live m s xs) (step : Destroyed t ys m out)
    (apart : ∀ j, footprint s xs j → ¬footprint t ys j) (guard : out.blocks[0]? = some none) :
    V.live out s xs :=
  V.frame live (fun _ mem => step.other _ (V.bound live mem) (apart _ mem)) guard step.runtime

private theorem expire (clean : reclaimed m) (j : Nat) : m.expire j = m := by
  cases h : m.blocks[j]? with
  | none => cases e : m.blocks.size <;> simp [Memory.expire,e,Memory.retire,h]
  | some block =>
    cases block with
    | none => cases e : m.blocks.size <;> simp [Memory.expire,e,Memory.retire,h]
    | some b => exact (clean _ _ h).elim

theorem leave_inactive {sc : Scope} (scope : m.scopes = [sc,{}]) (clean : reclaimed m) :
    m.leave = {m with scopes := [{}]} := by
  simp only [Memory.leave,scope]
  generalize sc.owned = ids
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    have step := expire (m := {m with scopes := [{}]}) clean j
    rw [List.foldl_cons]
    cases h : m.blocks[j]? with
    | none => simpa only [h,step] using ih
    | some block =>
      cases block with
      | none => simpa only [h,step] using ih
      | some b => exact (clean _ _ h).elim

end Theseus.Library.IntList.Caller
