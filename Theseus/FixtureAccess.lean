import Theseus.FixtureCheck

namespace Theseus.Fixture

/-- The prestate names both the original pointer and the current corresponding
subobject. The next step actually converts this glvalue to a number. -/
def ReadAt (s t : State) (a : Addr) (g : Nat) (n : Int) : Prop :=
  ∃ i k vs m code stack out b,
    s = .live (.cast i "LValueToRValue" :: k) (.loc a :: vs) m ∧
    i.atLoc.endsWith ":40:9" = true ∧
    t = .live code (.num n :: stack) out ∧
    savedValue m = .ok (.ptr a) ∧ tagFromRoot m = .ok (.loc a) ∧
    m.blocks[a.block]? = some (some b) ∧ b.phase = .live ∧ b.generation = g ∧
    m.load (.loc a) = .ok (.num n) ∧
    ∃ r root, m.lookup "d17" = .ok (.loc r) ∧ m.lookup "d19" = .ok (.loc r) ∧
      m.blocks[r.block]? = some (some root) ∧ root.phase = .live ∧ root.generation = g

variable {s t u : State} {p : Program} {w : List Fact}
variable {a : Addr} {g : Nat} {n : Int}

theorem rootAlias_sound {m : Memory} (h : rootAlias m g = true) :
    ∃ r root, m.lookup "d17" = .ok (.loc r) ∧ m.lookup "d19" = .ok (.loc r) ∧
      m.blocks[r.block]? = some (some root) ∧ root.phase = .live ∧ root.generation = g := by
  unfold rootAlias at h
  split at h
  · split at h
    · obtain ⟨rfl, live, gen⟩ := of_decide_eq_true h
      exact ⟨_, _, by assumption, by assumption, by assumption, live, gen⟩
    · contradiction
  · contradiction

theorem probe_read (h : probe s t = some (.read a g n)) : ReadAt s t a g n := by
  unfold probe at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i line
      unfold savedRead at h
      split at h
      · split at h
        · rename_i equal
          obtain ⟨rfl, rfl, live, rfl, aliasOk⟩ := equal
          cases h
          exact ⟨_, _, _, _, _, _, _, _, rfl, line, rfl, by assumption, by assumption,
            by assumption, live, rfl, by assumption, rootAlias_sound aliasOk⟩
        · contradiction
      · contradiction
    · contradiction
  · split at h <;> cases h
  · contradiction

/-- The evidence is a genuine step reachable from the input and followed
by a continuation to the same endpoint, preserving the given word. -/
def Reads (p : Program) (s : State) (w : List Fact) (u : State)
    (a : Addr) (g : Nat) (n : Int) : Prop :=
  ∃ r t left right, Walk p s left r ∧ Step p .all r t ∧ Walk p t right u ∧
    w = left ++ (observe r t ++ right) ∧ ReadAt r t a g n

theorem Walk.reads (path : Walk p s w u) (mem : Fact.read a g n ∈ w) :
    Reads p s w u a g n := by
  induction path with
  | refl => contradiction
  | @cons s t rest u st tail ih =>
    rcases List.mem_append.mp mem with now | later
    · have h : probe s t = some (.read a g n) := by simpa [observe] using now
      exact ⟨_, _, _, _, .refl, st, tail, rfl, probe_read h⟩
    · obtain ⟨r, v, left, right, pre, edge, post, eq, read⟩ := ih later
      exact ⟨r, v, _, right, .cons st pre, edge, post, by rw [eq, List.append_assoc], read⟩

/-- Marker is live on return from its field initialization. Read its
stored tag here, before any later constructor or destructor can run. -/
def InstalledAt (s t : State) (a : Addr) (g : Nat) (n : Int) : Prop :=
  ∃ i target k vs m code stack out b,
    s = .live (.initField i target ⟨"d9", .record "Marker", false⟩ :: k) (.loc a :: vs) m ∧
    t = .live code stack out ∧ out.blocks[a.block]? = some (some b) ∧
    b.phase = .live ∧ b.generation = g ∧
    (out.member (.loc a) "d3" >>= out.load) = .ok (.num n)

theorem probe_installed (h : probe s t = some (.installed a g n)) : InstalledAt s t a g n := by
  unfold probe at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · unfold savedRead at h
      split at h
      · split at h <;> cases h
      · contradiction
    · contradiction
  · split at h
    · cases h
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, by assumption, rfl, rfl, by assumption⟩
    · contradiction
  · contradiction

theorem probe_raised (h : probe s t = some (.raised n)) :
    ∃ i ty k vs m, s = .live (.throwValue i ty :: k) (.num n :: vs) m := by
  unfold probe at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · cases h
    exact ⟨_, _, _, _, _, rfl⟩
  · cases h
  · split at h
    · unfold savedRead at h
      split at h
      · split at h <;> cases h
      · contradiction
    · contradiction
  · split at h <;> cases h
  · contradiction

/-- Split at this occurrence of an extra observation, retaining the exact
suffix so that a later event can be located on the same execution. -/
theorem Walk.cut_probe {pre post : List Fact} {f : Fact} (path : Walk p s w u)
    (extra : f.event = none) (cut : w = pre ++ f :: post) :
    ∃ r t left, Walk p s left r ∧ Step p .all r t ∧ probe r t = some f ∧
      Walk p t post u ∧ w = left ++ (observe r t ++ post) := by
  induction path generalizing pre with
  | refl => simp at cut
  | @cons s t rest u st tail ih =>
    rw [observe, List.append_assoc] at cut
    obtain ⟨xs, eq⟩ : ∃ xs, (probe s t).toList ++ rest = xs ++ f :: post := by
      rcases List.append_eq_append_iff.mp cut with ⟨xs, _, h⟩ | ⟨xs, he, h⟩
      · exact ⟨xs, h⟩
      cases xs with
      | nil => exact ⟨[], h.symm⟩
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at h
        have mem : f ∈ (Ledger.observe s t).map Fact.life := by rw [he, h.1]; simp
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
        contradiction
    by_cases later : ∃ ys, rest = ys ++ f :: post
    · obtain ⟨ys, l⟩ := later
      obtain ⟨r, v, left, walk, edge, probed, suffix, whole⟩ := ih l
      exact ⟨r, v, _, .cons st walk, edge, probed, suffix, by rw [whole, List.append_assoc]⟩
    cases h : probe s t with
    | none => exact False.elim (later ⟨xs, by simpa [h] using eq⟩)
    | some y =>
      cases xs with
      | nil =>
        simp only [h, Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact ⟨_, _, [], .refl, st, h, tail, rfl⟩
      | cons z zs =>
        simp only [h, Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at eq
        exact False.elim (later ⟨zs, eq.2⟩)

theorem Walk.escaping {msg : String} (path : Walk p s w u)
    (mem : Fact.escaping n msg ∈ w) :
    ∃ i ty k vs m, let r := State.live (.throwValue i ty :: k) (.num n :: vs) m
      Reaches p .all s r ∧ Step p .all r (.final (.terminated msg)) ∧
      u = .final (.terminated msg) := by
  induction path with
  | refl => contradiction
  | @cons s t rest u st tail ih =>
    rcases List.mem_append.mp mem with now | later
    · have h : probe s t = some (.escaping n msg) := by simpa [observe] using now
      unfold probe at h
      split at h
      · split at h <;> cases h
      · split at h <;> cases h
      · cases h
        cases tail with
        | cons edge _ => cases edge
        | refl => exact ⟨_, _, _, _, _, .refl, st, rfl⟩
      · cases h
      · cases h
      · split at h
        · unfold savedRead at h
          split at h
          · split at h <;> cases h
          · contradiction
        · contradiction
      · split at h <;> cases h
      · contradiction
    · obtain ⟨i,ty,k,vs,m,pre,throwing,rfl⟩ := ih later
      exact ⟨i,ty,k,vs,m,.cons st pre,throwing,rfl⟩

end Theseus.Fixture
