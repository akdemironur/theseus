import Theseus.Examples
import Theseus.LedgerEvent

/-! Closed application certificates. Each observed word includes the unmodified
ledger. Additional probes watch the actual arguments of the placement
constructor, the Marker tag at adoption and dispatch, throw operands,
address formation and the conversion of *saved. No probe influences the
machine. -/

namespace Theseus.Fixture

inductive Fact where
  | life (e : Ledger.Event)
  | arguments (leftFirst : Bool) (a b : Int)
  | installed (obj : Addr) (generation : Nat) (tag : Int)
  | marker (obj : Addr) (tag : Int)
  | raised (n : Int)
  | escaping (n : Int) (reason : String)
  | address (a : Addr)
  | read (a : Addr) (generation : Nat) (n : Int)
  deriving Repr, DecidableEq

def Fact.event : Fact → Option Ledger.Event
  | .life e => some e
  | _ => none

/-- Canonical declaration IDs in these four translations. -/
def tagFromRoot (m : Memory) : Checked Value := do
  let x ← m.lookup "d17"
  let branch ← m.member x "d14"
  let marker ← m.member branch "d9"
  m.member marker "d3"

def savedValue (m : Memory) : Checked Value := m.lookup "d20" >>= m.load

/-- Both the declaration and retained reference must designate the same
live generation of the complete object at the time of access. -/
def rootAlias (m : Memory) (g : Nat) : Bool :=
  match m.lookup "d17", m.lookup "d19" with
  | .ok (.loc a), .ok (.loc r) =>
    match m.blocks[a.block]? with
    | some (some b) => decide (a = r ∧ b.phase = .live ∧ b.generation = g)
    | _ => false
  | _, _ => false

/-- Address of the glvalue being read, the value of the original pointer,
the member selected from x, and the actual conversion result must agree.
The location selects just the conversion of *saved, excluding the other
operand of !=. Both orders of evaluation of != remain possible. -/
def savedRead (m : Memory) (a : Addr) (n : Int) : Option Fact :=
  match savedValue m, tagFromRoot m, m.blocks[a.block]?, m.load (.loc a) with
  | .ok (.ptr p), .ok (.loc t), some (some b), .ok (.num v) =>
    if p = a ∧ t = a ∧ b.phase = .live ∧ v = n ∧ rootAlias m b.generation = true then
      some (.read a b.generation n) else none
  | _, _, _, _ => none

def probe : State → State → Option Fact
  | .live (.construct _ _ order :: .commitClass .. :: _) vs _, _ =>
    match (gather order vs).1 with
    | [_, .num a, .num b] => some (.arguments (order.idxOf 1 < order.idxOf 2) a b)
    | _ => none
  | .live (.destroy "_ZN6MarkerD1Ev" (.loc a) :: _) _ m, _ =>
    match m.member (.loc a) "d3" >>= m.load with
    | .ok (.num v) => some (.marker a v)
    | _ => none
  | .live (.throwValue .. :: _) (.num n :: _) _, .final (.terminated reason) =>
    some (.escaping n reason)
  | .live (.throwValue .. :: _) (.num n :: _) _, _ => some (.raised n)
  | .live (.unary _ "&" _ :: _) _ _, .live _ (.ptr a :: _) _ => some (.address a)
  | .live (.cast i "LValueToRValue" :: _) (.loc a :: _) m, .live _ (.num n :: _) _ =>
    if i.atLoc.endsWith ":40:9" then savedRead m a n else none
  | .live (.initField _ _ ⟨"d9", .record "Marker", false⟩ :: _) (.loc a :: _) _,
      .live _ _ out =>
    match out.blocks[a.block]?, out.member (.loc a) "d3" >>= out.load with
    | some (some {phase := .live, generation := g, ..}), .ok (.num n) => some (.installed a g n)
    | _, _ => none
  | _, _ => none

def observe (s t : State) : List Fact :=
  (Ledger.observe s t).map Fact.life ++ (probe s t).toList

inductive Walk (p : Program) : State → List Fact → State → Prop where
  | refl : Walk p s [] s
  | cons : Step p .all s t → Walk p t w u → Walk p s (observe s t ++ w) u

variable {p : Program} {s t u : State} {w : List Fact} {o : Outcome}

theorem observe_erase (s t : State) :
    (observe s t).filterMap Fact.event = Ledger.observe s t := by
  have life (xs : List Ledger.Event) : (xs.map Fact.life).filterMap Fact.event = xs := by
    induction xs <;> simp [Fact.event, *]
  have extra : (probe s t).toList.filterMap Fact.event = [] := by
    unfold probe
    split
    all_goals first
      | rfl
      | split <;> rfl
      | split
        · unfold savedRead
          split
          · split <;> rfl
          · rfl
        · rfl
  rw [observe, List.filterMap_append, life, extra, List.append_nil]

theorem Walk.erase (h : Walk p s w t) :
    Ledger.Walk p .all s (w.filterMap Fact.event) t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => rw [List.filterMap_append, observe_erase]; exact .cons h ih

theorem of_ledger {v : List Ledger.Event} (h : Ledger.Walk p .all s v t) :
    ∃ w, Walk p s w t ∧ w.filterMap Fact.event = v := by
  induction h with
  | refl => exact ⟨_, .refl, rfl⟩
  | cons h _ ih =>
    obtain ⟨w, rest, rfl⟩ := ih
    exact ⟨_, .cons h rest, by rw [List.filterMap_append, observe_erase]⟩

abbrev Result := List Fact × Outcome

/-- A cutoff cannot satisfy a universal check. An existential check needs
an actual witness. Used only for ground facts about imported programs. -/
def certify (p : Program) (arity : Nat) (accept : Result → Bool) (univ : Bool) :
    Nat → State → List Fact → Bool
  | _, .final o, seen => accept (seen.reverse, o)
  | 0, .live .., _ => false
  | n+1, s@(.live ..), seen =>
    let next := successors p arity s
    let sub := fun t => certify p arity accept univ n t ((observe s t).reverse ++ seen)
    if univ then next.2 && next.1.all sub else next.1.any sub

variable {arity n : Nat} {seen : List Fact} {accept : Result → Bool}

theorem witness (h : certify p arity accept false n s seen = true) :
    ∃ w o, Walk p s w (.final o) ∧ accept (seen.reverse ++ w, o) = true := by
  induction n generalizing s seen with
  | zero =>
    cases s with
    | final => exact ⟨_, _, .refl, by simpa [certify] using h⟩
    | live => contradiction
  | succ n ih =>
    cases s with
    | final => exact ⟨_, _, .refl, by simpa [certify] using h⟩
    | live =>
      simp only [certify, Bool.false_eq_true, ite_false, List.any_eq_true] at h
      obtain ⟨t, mem, next⟩ := h
      obtain ⟨rest, o, path, eq⟩ := ih next
      exact ⟨_, o, .cons (successors_sound _ _ _ _ mem) path,
        by simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using eq⟩

theorem coverage (h : certify p arity accept true n s seen = true)
    (path : Walk p s w (.final o)) : accept (seen.reverse ++ w, o) = true := by
  induction n generalizing s seen w with
  | zero =>
    cases s with
    | final =>
      cases path with
      | refl => simpa [certify] using h
      | cons st _ => cases st
    | live => contradiction
  | succ n ih =>
    cases path with
    | refl => simpa [certify] using h
    | cons st tail =>
      cases s with
      | final => cases st
      | live =>
        simp only [certify, ite_true, Bool.and_eq_true, List.all_eq_true] at h
        have pass := h.2 _ (successors_complete _ _ _ _ h.1 st)
        simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using ih pass tail

def checks (p : Program) (arity n : Nat) (expected : List Result) : Bool :=
  certify p arity (fun r => decide (r ∈ expected)) true n (initial p) [] &&
    expected.all (fun r => certify p arity (fun t => decide (t = r)) false n (initial p) [])

theorem exact_of_checks {expected : List Result} (ok : checks p arity n expected = true)
    (w : List Fact) (o : Outcome) :
    Walk p (initial p) w (.final o) ↔ (w, o) ∈ expected := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  constructor
  · intro h
    exact of_decide_eq_true (coverage ok.1 h)
  · intro h
    obtain ⟨rest, out, path, eq⟩ := witness (ok.2 _ h)
    simp at eq
    rwa [← eq.1, ← eq.2]

end Theseus.Fixture
