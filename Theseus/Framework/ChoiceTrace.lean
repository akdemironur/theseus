import Theseus.Framework.Receipt

/-! A single-pass producer for the ordered policy. Keep failed candidates
and their source order. A trace is an observation of the resolver. It
cannot replace the typed receipt or its current proof obligations. -/
namespace Theseus.Framework.Revalidate.ChoiceTrace

structure Scan where
  answer : Option Candidate
  index : Nat
  next : Nat
  visited : List Lean.Name

def start : Scan := ⟨none,0,0,[]⟩

private def prefer (cfg : Policy) (task : Task) (best : Option Candidate) (x : Candidate) :=
  if x.task ≠ task ∨ x.law ∈ cfg.disabled then best else
  match best with
  | none => some x
  | some prior =>
    if prior.priority < x.priority ∨
      (prior.priority = x.priority ∧ x.cost < prior.cost) then some x else best

/-- Each candidate is visited once. The selected ordinal changes only
when the winner actually changes, even for duplicate registrations. -/
def visit (cfg : Policy) (task : Task) (s : Scan) (x : Candidate) : Scan :=
  let best := prefer cfg task s.answer x
  ⟨best, if best = s.answer then s.index else s.next, s.next+1, x.law :: s.visited⟩

def run (cfg : Policy) (task : Task) : Scan :=
  if cfg.rules.length > cfg.fuel then start else cfg.rules.foldl (visit cfg task) start

private theorem project (cfg : Policy) (task : Task) (xs : List Candidate) (s : Scan) :
    (xs.foldl (visit cfg task) s).answer = xs.foldl (prefer cfg task) s.answer := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (visit cfg task s x)

theorem result (cfg : Policy) (task : Task) :
    (run cfg task).answer = cfg.choose task := by
  unfold run Policy.choose
  split
  · rfl
  · exact project cfg task cfg.rules start

private theorem order (cfg : Policy) (task : Task) (xs : List Candidate) (s : Scan) :
    (xs.foldl (visit cfg task) s).visited.reverse =
      s.visited.reverse ++ xs.map Candidate.law := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,visit,List.reverse_cons,List.map_cons,
      List.append_assoc,List.singleton_append]

theorem attempted (cfg : Policy) (task : Task) :
    (run cfg task).visited.reverse =
      if cfg.rules.length > cfg.fuel then [] else cfg.rules.map Candidate.law := by
  unfold run
  split
  · rfl
  · exact order cfg task cfg.rules start

private def tracks (xs : List Candidate) (s : Scan) : Prop :=
  s.next = xs.length ∧ ∀ c, s.answer = some c → xs[s.index]? = some c

private theorem extend (cfg : Policy) (t : Task) (s : Scan) (x : Candidate)
    (xs : List Candidate) (h : tracks xs s) : tracks (xs ++ [x]) (visit cfg t s x) := by
  constructor
  · simp [visit,h.1]
  intro c chosen
  change prefer cfg t s.answer x = some c at chosen
  by_cases eq : prefer cfg t s.answer x = s.answer
  · have atIndex := h.2 c (eq.symm.trans chosen)
    have bound : s.index < xs.length := (List.getElem?_eq_some_iff.mp atIndex).choose
    simpa only [visit,ite_eq_left eq,List.getElem?_append_left bound] using atIndex
  · have selected : prefer cfg t s.answer x = some x := by
      have options : prefer cfg t s.answer x = s.answer ∨
          prefer cfg t s.answer x = some x := by
        unfold prefer
        split
        · exact Or.inl rfl
        · split
          · exact Or.inr rfl
          · split
            · exact Or.inr rfl
            · exact Or.inl rfl
      exact options.resolve_left eq
    have same := Option.some.inj (selected.symm.trans chosen)
    subst c
    simp [visit,eq,h.1]

private theorem preserve (cfg : Policy) (t : Task) (xs ys : List Candidate) (s : Scan)
    (h : tracks ys s) : tracks (ys ++ xs) (xs.foldl (visit cfg t) s) := by
  induction xs generalizing ys s with
  | nil => simpa
  | cons x xs ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using
      ih (ys ++ [x]) (visit cfg t s x) (extend cfg t s x ys h)

theorem selected (cfg : Policy) (t : Task) (c : Candidate)
    (h : (run cfg t).answer = some c) : cfg.rules[(run cfg t).index]? = some c := by
  unfold run at h ⊢
  split at h <;> rename_i budget
  · contradiction
  · rw [ite_eq_right budget]
    exact (preserve cfg t cfg.rules [] start ⟨rfl,by simp [start]⟩).2 c h

structure Report where
  tape : List Nat
  candidates : List Lean.Name

/-- Visit precisely the search leaves, in the order in which readBack
consumes its instructions. Source reads stay in the validation pass. -/
def collect (cfg : Policy) : Plan → Report
  | .search t =>
    let s := run cfg t
    ⟨if s.answer.isSome then [s.index] else [], s.visited.reverse⟩
  | .both l r =>
    let a := collect cfg l
    let b := collect cfg r
    ⟨a.tape ++ b.tape,a.candidates ++ b.candidates⟩
  | _ => ⟨[],[]⟩

def searches : Plan → Nat
  | .search _ => 1
  | .both l r => searches l + searches r
  | _ => 0

theorem count (cfg : Policy) (p : Plan) :
    (collect cfg p).candidates.length =
      searches p * (if cfg.rules.length > cfg.fuel then 0 else cfg.rules.length) := by
  induction p with
  | search t =>
    simp only [collect,attempted,searches,Nat.one_mul]
    split <;> simp
  | both l r hl hr => simp only [collect,List.length_append,hl,hr,searches,Nat.add_mul]
  | _ => simp [collect,searches]

variable {Δ : Type}

theorem read (w : World Δ) (p : Plan) (ok : p.Complete (p.resolve w)) (rest : List Nat) :
    p.readBack (p.capture w) ((collect w.policy p).tape ++ rest) = some (p.resolve w,rest) := by
  induction p generalizing rest with
  | search t =>
    simp only [Plan.Complete,Plan.resolve] at ok
    obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp ok
    have h := (result w.policy t).trans found
    have chosen := selected w.policy t c h
    simp [collect,Plan.capture,Plan.readBack,Plan.resolve,found,h,chosen]
  | both l r hl hr =>
    simp only [Plan.Complete,Plan.resolve] at ok
    simp only [collect,Plan.readBack,Plan.capture,Plan.resolve,List.append_assoc,
      hl ok.1,Option.bind_some,Option.bind_eq_bind,hr ok.2]
    rfl
  | _ => rfl

theorem loaded {p : Plan} {law : Plan.Law Δ p} {w : World Δ} {r : Plan.Receipt Δ p}
    (h : Plan.Checked law w r) :
    Plan.Loaded r (collect w.policy p).tape := by
  have done := read w p (h.fresh.symm ▸ h.complete) []
  exact ⟨by simpa only [List.append_nil,h.reads,h.fresh] using done⟩

#print axioms result
#print axioms attempted
#print axioms selected
#print axioms count
#print axioms read
#print axioms loaded

end Theseus.Framework.Revalidate.ChoiceTrace
