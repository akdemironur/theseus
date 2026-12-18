/-! A closed C++20 execution graph for two-thread message passing. The
writer stores an integer payload, then publishes one in an atomic flag.
The reader loads the flag once and copies the data to a separate result
only on observing one. Main initializes the objects and starts and joins
both threads in writer/reader order. -/

namespace Theseus.MP

structure Program where
  payload : Int
  /-- A false field selects relaxed order on this side. -/
  release : Bool
  acquire : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Outcome where
  | returned (value : Int)
  | race
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Event where
  | initData | initResult | initFlag | startWriter | startReader
  | writerBegin | writeData | storeFlag | writerEnd
  | readerBegin | loadFlag | readData | writeResult | readerEnd
  | joinWriter | joinReader | readResult
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Within-thread order. On a miss neither the data read nor the result
    assignment occurs. Constructors and joins denote successful returns. -/
inductive Sequenced (observed : Bool) : Event → Event → Prop
  | init₁ : Sequenced observed .initData .initResult
  | init₂ : Sequenced observed .initResult .initFlag
  | spawn₁ : Sequenced observed .initFlag .startWriter
  | spawn₂ : Sequenced observed .startWriter .startReader
  | join₁ : Sequenced observed .startReader .joinWriter
  | join₂ : Sequenced observed .joinWriter .joinReader
  | finish : Sequenced observed .joinReader .readResult
  | writer : Sequenced observed .writerBegin .writeData
  | publish : Sequenced observed .writeData .storeFlag
  | published : Sequenced observed .storeFlag .writerEnd
  | reader : Sequenced observed .readerBegin .loadFlag
  | loaded : Sequenced observed .loadFlag .readerEnd
  | branch (h : observed = true) : Sequenced observed .loadFlag .readData
  | copy (h : observed = true) : Sequenced observed .readData .writeResult
  | copied (h : observed = true) : Sequenced observed .writeResult .readerEnd
  | trans {a b c} : Sequenced observed a b → Sequenced observed b c → Sequenced observed a c

/-- The flag has one initialization followed by one store. -/
inductive ModificationOrder : Event → Event → Prop
  | flag : ModificationOrder .initFlag .storeFlag

/-- A Boolean selects one candidate source for the sole atomic load. -/
inductive ReadsFrom : Bool → Event → Event → Prop
  | initial : ReadsFrom false .initFlag .loadFlag
  | published : ReadsFrom true .storeFlag .loadFlag

inductive Synchronizes (p : Program) (observed : Bool) : Event → Event → Prop
  | spawnWriter : Synchronizes p observed .startWriter .writerBegin
  | spawnReader : Synchronizes p observed .startReader .readerBegin
  | joinWriter : Synchronizes p observed .writerEnd .joinWriter
  | joinReader : Synchronizes p observed .readerEnd .joinReader
  | flag (rel : p.release = true) (acq : p.acquire = true)
      (rf : ReadsFrom observed .storeFlag .loadFlag) :
      Synchronizes p observed .storeFlag .loadFlag

/-- N4861 [intro.races]/11. There are no consume operations in this fragment. -/
inductive HB (p : Program) (observed : Bool) : Event → Event → Prop
  | sb {a b} : Sequenced observed a b → HB p observed a b
  | sw {a b} : Synchronizes p observed a b → HB p observed a b
  | trans {a b c} : HB p observed a b → HB p observed b c → HB p observed a c

/-- A topological numbering for proving absence of paths. It imposes no
    extra order on independent events. -/
def Event.rank : Event → Nat
  | .initData => 0 | .initResult => 1 | .initFlag => 2
  | .startWriter => 3 | .startReader => 4
  | .writerBegin => 5 | .writeData => 6 | .storeFlag => 7 | .writerEnd => 8
  | .readerBegin => 9 | .loadFlag => 10 | .readData => 11
  | .writeResult => 12 | .readerEnd => 13
  | .joinWriter => 14 | .joinReader => 15 | .readResult => 16

variable {p : Program} {observed : Bool} {a b : Event}

theorem HB.rank (h : HB p observed a b) : a.rank < b.rank := by
  induction h with
  | sb h =>
    induction h with
    | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂
    | _ => decide
  | sw h => cases h <;> decide
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

theorem hb_irrefl (p : Program) (observed : Bool) (a : Event) : ¬ HB p observed a a :=
  fun h => Nat.lt_irrefl _ h.rank

/-- Without flag synchronization, the writer can reach only its own
    remaining evaluations and the join/return suffix in main. -/
private def writerSide : Event → Bool
  | .writeData | .storeFlag | .writerEnd | .joinWriter | .joinReader | .readResult => true
  | _ => false

private theorem cross (h : HB p observed a b) (ha : writerSide a = true) :
    writerSide b = true ∨ (observed = true ∧ p.release = true ∧ p.acquire = true) := by
  induction h with
  | sb h =>
    left
    induction h with
    | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)
    | _ => first | rfl | contradiction
  | sw h =>
    cases h with
    | flag rel acq rf => cases rf; exact .inr ⟨rfl, rel, acq⟩
    | _ => first | exact .inl rfl | contradiction
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ ha).elim ih₂ Or.inr

theorem data_order_iff (p : Program) (observed : Bool) :
    HB p observed .writeData .readData ↔
      observed = true ∧ p.release = true ∧ p.acquire = true := by
  constructor
  · intro h
    exact (cross h rfl).resolve_left (by decide)
  · rintro ⟨rfl, rel, acq⟩
    exact .trans (.sb .publish) (.trans (.sw (.flag rel acq .published)) (.sb (.branch rfl)))

/-- The load cannot precede its source or ignore a later flag modification
    which happens before the load. -/
def Coherent (p : Program) (observed : Bool) (src : Event) : Prop :=
  ¬ HB p observed .loadFlag src ∧
  ∀ newer, ModificationOrder src newer → ¬ HB p observed newer .loadFlag

theorem coherent (p : Program) (rf : ReadsFrom observed a .loadFlag) :
    Coherent p observed a := by
  cases rf with
  | initial =>
    constructor
    · exact fun h => absurd h.rank (by decide)
    · intro newer mo h
      cases mo
      exact (cross h rfl).elim (by decide) (fun h => Bool.false_ne_true h.1)
  | published =>
    exact ⟨fun h => absurd h.rank (by decide), fun _ mo => by cases mo⟩

/-- Cross-thread conflicting pairs involving a non-atomic access. Atomic
    initialization is ordered by thread creation. Atomic store/load is absent. -/
inductive Conflict (observed : Bool) : Event → Event → Prop
  | initDataWrite : Conflict observed .initData .writeData
  | initDataRead (h : observed = true) : Conflict observed .initData .readData
  | initResultWrite (h : observed = true) : Conflict observed .initResult .writeResult
  | initFlagStore : Conflict observed .initFlag .storeFlag
  | initFlagLoad : Conflict observed .initFlag .loadFlag
  | data (h : observed = true) : Conflict observed .writeData .readData
  | result (h : observed = true) : Conflict observed .writeResult .readResult

def DataRace (p : Program) (observed : Bool) : Prop :=
  ∃ a b, Conflict observed a b ∧ ¬ HB p observed a b ∧ ¬ HB p observed b a

private theorem init_write (p : Program) (observed : Bool) :
    HB p observed .initFlag .writeData :=
  .trans (.sb .spawn₁) (.trans (.sw .spawnWriter) (.sb .writer))

private theorem init_load (p : Program) (observed : Bool) :
    HB p observed .initFlag .loadFlag :=
  .trans (.sb (.trans .spawn₁ .spawn₂)) (.trans (.sw .spawnReader) (.sb .reader))

theorem joined (p : Program) (h : observed = true) :
    HB p observed .writeResult .readResult :=
  .trans (.sb (.copied h)) (.trans (.sw .joinReader) (.sb .finish))

theorem race_iff (p : Program) (observed : Bool) :
    DataRace p observed ↔
      observed = true ∧ ¬ (p.release = true ∧ p.acquire = true) := by
  constructor
  · rintro ⟨a, b, conflict, no, _⟩
    cases conflict with
    | initDataWrite => exact absurd (.trans (.sb (.trans .init₁ .init₂)) (init_write p observed)) no
    | initDataRead h =>
      exact absurd (.trans (.sb (.trans .init₁ .init₂))
        (.trans (init_load p observed) (.sb (.branch h)))) no
    | initResultWrite h =>
      exact absurd (.trans (.sb .init₂)
        (.trans (init_load p observed) (.sb (.trans (.branch h) (.copy h))))) no
    | initFlagStore => exact absurd (.trans (init_write p observed) (.sb .publish)) no
    | initFlagLoad => exact absurd (init_load p observed) no
    | result h => exact absurd (joined p h) no
    | data h => exact ⟨h, fun ra => no ((data_order_iff p observed).mpr ⟨h, ra⟩)⟩
  · rintro ⟨h, relaxed⟩
    exact ⟨_, _, .data h, fun hb => relaxed ((data_order_iff p observed).mp hb).2,
      fun hb => absurd hb.rank (by decide)⟩

theorem release_acquire_safe (payload : Int) (observed : Bool) :
    ¬ DataRace ⟨payload, true, true⟩ observed := by
  simp [race_iff]

inductive Cell where
  | data | result
  deriving Repr, BEq, DecidableEq, Inhabited

def Cell.read : Cell → Event
  | .data => .readData
  | .result => .readResult

inductive Writes (observed : Bool) : Cell → Event → Prop
  | dataZero : Writes observed .data .initData
  | resultZero : Writes observed .result .initResult
  | payload : Writes observed .data .writeData
  | copy (h : observed = true) : Writes observed .result .writeResult

/-- The value of a non-atomic read comes from a preceding write to that
    object with no intervening write to it, as in [intro.races]/13. -/
def Visible (p : Program) (observed : Bool) (cell : Cell) (src : Event) : Prop :=
  Writes observed cell src ∧ HB p observed src cell.read ∧
    ∀ other, Writes observed cell other → HB p observed src other → ¬ HB p observed other cell.read

theorem missed_visible (p : Program) : Visible p false .result .initResult := by
  refine ⟨.resultZero, .sb (.trans .init₂ (.trans .spawn₁ (.trans .spawn₂
    (.trans .join₁ (.trans .join₂ .finish))))), ?_⟩
  intro other write h
  cases write with
  | resultZero => exact absurd h (hb_irrefl _ _ _)
  | copy seen => contradiction

theorem data_visible (p : Program) (rel : p.release = true) (acq : p.acquire = true) :
    Visible p true .data .writeData := by
  refine ⟨.payload, (data_order_iff p true).mpr ⟨rfl, rel, acq⟩, ?_⟩
  intro other write h
  cases write <;> exact absurd h.rank (by decide)

theorem result_visible (p : Program) : Visible p true .result .writeResult := by
  refine ⟨.copy rfl, joined p rfl, ?_⟩
  intro other write h
  cases write <;> exact absurd h.rank (by decide)

/-- The relational judgment refers only to the event graph and selected
    read source. A race records UB without assigning a value to the read. -/
inductive Permitted (p : Program) : Bool → Outcome → Prop
  | missed (rf : ReadsFrom false .initFlag .loadFlag)
      (coh : Coherent p false .initFlag) (safe : ¬ DataRace p false)
      (result : Visible p false .result .initResult) : Permitted p false (.returned 0)
  | observed (rf : ReadsFrom true .storeFlag .loadFlag)
      (coh : Coherent p true .storeFlag) (safe : ¬ DataRace p true)
      (data : Visible p true .data .writeData)
      (result : Visible p true .result .writeResult) : Permitted p true (.returned p.payload)
  | race (rf : ReadsFrom true .storeFlag .loadFlag)
      (coh : Coherent p true .storeFlag) (bad : DataRace p true) : Permitted p true .race

def eval (p : Program) (observed : Bool) : Outcome :=
  if observed then
    if p.release && p.acquire then .returned p.payload else .race
  else .returned 0

theorem eval_sound (p : Program) (observed : Bool) : Permitted p observed (eval p observed) := by
  cases observed with
  | false =>
    exact .missed .initial (coherent p .initial) (by simp [race_iff]) (missed_visible p)
  | true =>
    by_cases h : p.release = true ∧ p.acquire = true
    · rw [eval, ite_eq_left rfl, ite_eq_left (Bool.and_eq_true _ _ |>.mpr h)]
      exact .observed .published (coherent p .published) (by simp [race_iff, h])
        (data_visible p h.1 h.2) (result_visible p)
    · rw [eval, ite_eq_left rfl, ite_eq_right (by simpa using h)]
      exact .race .published (coherent p .published) ((race_iff p true).mpr ⟨rfl, h⟩)

theorem eval_complete {o : Outcome} (h : Permitted p observed o) : eval p observed = o := by
  cases h with
  | missed => rfl
  | observed _ _ _ data _ =>
    have ra := ((data_order_iff p true).mp data.2.1).2
    simp [eval, ra.1, ra.2]
  | race _ _ bad =>
    have relaxed := ((race_iff p true).mp bad).2
    simp [eval, relaxed]

theorem eval_iff (p : Program) (observed : Bool) (o : Outcome) :
    eval p observed = o ↔ Permitted p observed o := by
  constructor
  · rintro rfl
    exact eval_sound p observed
  · exact eval_complete

def outcomes (p : Program) : List Outcome :=
  if eval p false = eval p true then [eval p false] else [eval p false, eval p true]

theorem outcomes_iff (p : Program) (o : Outcome) :
    o ∈ outcomes p ↔ ∃ observed, Permitted p observed o := by
  simp only [← eval_iff, Bool.exists_bool]
  unfold outcomes
  split <;> simp_all [eq_comm]

/-- The writer's data assignment is visible to main after both joins on
    every race-free path, even if the reader did not observe publication. -/
theorem writer_joined (p : Program) (observed : Bool) :
    HB p observed .writeData .readResult :=
  .trans (.sb (.trans .publish .published))
    (.trans (.sw .joinWriter) (.sb (.trans .join₂ .finish)))

theorem release_acquire_outcomes (payload : Int) (o : Outcome) :
    o ∈ outcomes ⟨payload, true, true⟩ ↔ o = .returned 0 ∨ o = .returned payload := by
  rw [outcomes_iff]
  simp only [← eval_iff, Bool.exists_bool, eval]
  simp [eq_comm]

theorem relaxed_outcomes (p : Program) (relaxed : ¬ (p.release = true ∧ p.acquire = true))
    (o : Outcome) : o ∈ outcomes p ↔ o = .returned 0 ∨ o = .race := by
  rw [outcomes_iff]
  simp only [← eval_iff, Bool.exists_bool, eval]
  simp [relaxed]
  exact or_congr eq_comm eq_comm

theorem permitted_race_iff (p : Program) (observed : Bool) :
    Permitted p observed .race ↔ DataRace p observed := by
  rw [← eval_iff, race_iff]
  cases observed <;> simp [eval]

end Theseus.MP
