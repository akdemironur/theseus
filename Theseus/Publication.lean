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

/-- The load cannot precede its source or ignore a later flag modification
    which happens before the load. -/
def Coherent (p : Program) (observed : Bool) (src : Event) : Prop :=
  ¬ HB p observed .loadFlag src ∧
  ∀ newer, ModificationOrder src newer → ¬ HB p observed newer .loadFlag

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

end Theseus.MP
