import Theseus.Framework.Lower

namespace Theseus.Framework.Lower

/-- The admitted continuation contains no pending destructors, including in
the parameter scope. Locals added by this machine are all scalars. -/
def Flat (m : Memory) : Prop := ∀ s ∈ m.scopes, s.exits = []

def Clean : Config → Prop
  | .live _ _ m => Flat m
  | .final _ => True

variable {m out : Memory} {v a b : Value} {loc : Addr}

theorem Flat.cleanup (h : Flat m) : cleanupCode m = [.expire] := by
  cases e : m.scopes with
  | nil => simp [cleanupCode,Memory.actions,e]
  | cons s tail =>
    have z := h s (by rw [e]; exact List.mem_cons_self)
    simp [cleanupCode,Memory.actions,e,z,Memory.interleaveExits]

theorem Flat.enter (h : Flat m) : Flat m.enter := by
  simp [Flat,Memory.enter] at h ⊢
  exact h

theorem leaveScopes (m : Memory) : m.leave.scopes = m.scopes.tail := by
  unfold Memory.leave
  cases e : m.scopes with
  | nil => exact e
  | cons s rest =>
    simp only [List.tail_cons]
    generalize h : {m with scopes := rest} = old
    have hs : old.scopes = rest := by rw [← h]
    clear h
    induction s.owned generalizing old with
    | nil => exact hs
    | cons id ids ih =>
      rw [List.foldl_cons]
      apply ih
      split <;> exact hs

theorem Flat.leave (h : Flat m) : Flat m.leave := by
  unfold Flat
  rw [leaveScopes]
  exact fun s mem => h s (List.mem_of_mem_tail mem)

theorem Flat.reserve (h : Flat m) {d : Param} (eq : m.reserveLocal d = .ok (out,loc)) :
    Flat out := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [Memory.reserveLocal, Memory.reserve, limit] at eq
    contradiction
  cases m with
  | mk blocks scopes =>
    cases scopes with
    | nil =>
      simp [Memory.reserveLocal,Memory.reserve] at eq
      change ¬2147483648 ≤ blocks.size at limit
      simp [limit] at eq
      contradiction
    | cons s ss =>
      change ¬2147483648 ≤ blocks.size at limit
      simp [Memory.reserveLocal,Memory.reserve,limit] at eq
      cases eq
      simpa [Flat] using h

theorem Flat.write (h : Flat m) (eq : m.write a b = .ok out) : Flat out := by
  unfold Memory.write at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> first | contradiction | cases eq; exact h

private theorem bind_ok {α β : Type} {e : Except Fault α} {f : α → Except Fault β}
    {y : β} (h : (e >>= f) = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error _ => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem Flat.init (h : Flat m) (eq : m.initScalar loc v = .ok out) : Flat out := by
  unfold Memory.initScalar at eq
  obtain ⟨_,_,e⟩ := bind_ok eq
  split at e <;> first | contradiction | cases e; exact h

theorem Flat.binary (h : Flat m) {op : String} {ty : Ty}
    (eq : binaryOp m ty op a b = .ok (out,v)) : Flat out := by
  unfold binaryOp at eq
  split at eq
  · obtain ⟨_,_,e⟩ := bind_ok eq
    split at e
    · obtain ⟨_,_,e⟩ := bind_ok e
      obtain ⟨_,w,e⟩ := bind_ok e
      cases e
      exact h.write w
    · obtain ⟨_,_,e⟩ := bind_ok e
      obtain ⟨_,_,e⟩ := bind_ok e
      obtain ⟨_,w,e⟩ := bind_ok e
      cases e
      exact h.write w
  · obtain ⟨_,_,e⟩ := bind_ok eq
    cases e
    exact h

theorem Flat.inc (h : Flat m) (eq : unaryOp m .int "++" false a = .ok (out,v)) :
    Flat out := by
  simp only [unaryOp] at eq
  obtain ⟨_,_,e⟩ := bind_ok eq
  obtain ⟨_,_,e⟩ := bind_ok e
  split at e
  · obtain ⟨_,_,e⟩ := bind_ok e
    obtain ⟨_,_,e⟩ := bind_ok e
    obtain ⟨_,_,e⟩ := bind_ok e
    obtain ⟨_,w,e⟩ := bind_ok e
    cases e
    exact h.write w
  · obtain ⟨_,_,e⟩ := bind_ok e
    obtain ⟨_,_,e⟩ := bind_ok e
    obtain ⟨_,w,e⟩ := bind_ok e
    cases e
    exact h.write w

theorem clean_fault (site : String) (f : Fault) : Clean (fault site f) := by
  cases f <;> exact True.intro

private theorem clean_comb (h : Flat m) (site : String) (ty : Ty) (op : String) (ord : Order)
    (k : Pending) (vs : Stack) : Clean (combine site ty op ord k vs m) := by
  unfold combine
  split
  · cases ord <;> simp only [storeResult] <;> split
    all_goals first | exact clean_fault _ _ | exact h.binary (by assumption)
  · exact True.intro

theorem Move.clean {s t : Config} (step : Move s t) (start : Clean s) : Clean t := by
  cases step with
  | @take pc vs m ord =>
    change Flat m at start
    cases pc with
    | nil => simp only [next]; split <;> exact True.intro
    | cons c k =>
      change Clean (runCmd ord c k vs m)
      cases c
      case' val v => cases v
      case' place p => cases p
      case' perform a => cases a
      all_goals simp only [runCmd]
      case add | cmp => exact clean_comb start _ _ _ _ _ _
      case reserve =>
        split
        · exact start.reserve (by assumption)
        · exact clean_fault _ _
      case init =>
        split
        · exact clean_fault _ _
        · split
          · exact start.init (by assumption)
          · exact clean_fault _ _
      case inc =>
        split
        · exact clean_fault _ _
        · unfold storeResult
          split
          · exact start.inc (by assumption)
          · exact clean_fault _ _
      all_goals
        repeat' first
          | split
          | simp only [push, empty, choose]
      all_goals first
        | exact start
        | exact start.enter
        | exact start.leave
        | exact clean_fault _ _
        | exact True.intro

end Theseus.Framework.Lower
