import Theseus.Control

namespace Theseus

/-- N4861 [dcl.init.aggr]/2,6 and [dcl.init]/17.6.2.2. Each supplied
    clause initializes the next base or field before the next clause runs.
    The remainder is reserved for the implicit suffix. -/
inductive Elements (obj : Value) : List Param → List Expr → Code → Prop where
  | done : Elements obj fs [] []
  | next : Elements obj fs xs code →
      Elements obj (f :: fs) (x :: xs) (.evalField (some obj) f x :: code)

def explicitElements (obj : Value) (fs : List Param) (xs : List Expr) : Code :=
  (fs.zip xs).map fun (f, e) => .evalField (some obj) f e

theorem elements_iff :
    Elements obj fs xs code ↔ xs.length ≤ fs.length ∧ explicitElements obj fs xs = code := by
  constructor
  · intro h
    induction h with
    | done => simp [explicitElements]
    | next _ ih => exact ⟨Nat.succ_le_succ ih.1, by rw [← ih.2]; rfl⟩
  · rintro ⟨hlen, rfl⟩
    induction xs generalizing fs with
    | nil => simp [explicitElements]; exact .done
    | cons x xs ih =>
      cases fs with
      | nil => simp at hlen
      | cons f fs => exact .next (ih (Nat.le_of_succ_le_succ hlen))

theorem Elements.count (h : Elements obj fs xs code) : code.length = xs.length := by
  induction h with
  | done => rfl
  | next _ ih => exact congrArg Nat.succ ih

/-- The memory primitive reserves the destination and prepares its rows.
    It cannot inspect, evaluate or reorder any initializer. -/
structure AggregateSite where
  record : Record
  obj : Value
  setup : Code
  memory : Memory

def aggregateSite (p : Program) (i : Info) (k : Code) (m : Memory) : Checked AggregateSite := do
  let .record name := i.ty | throw (.unsupported "aggregate result type")
  let some r := p.records.find? (·.name == name) | throw (.unsupported "missing aggregate")
  let site := constructionSite k
  let (m, obj) ← m.beginRecord r.fields (some i.ty) p.records (arrayDestination site) (baseDestination site)
    (← inheritedZero m site) (← recordDestination m site)
  return ⟨r, obj, ← rowSetup i obj r.fields m, m⟩

/-- The source form selects the elaborated suffix. Only that suffix runs
    with the new receiver. Registration follows the last successful field. -/
inductive AggregateInit (i : Info) (form : AggregateForm) (xs : List Expr) (k : Code)
    (vs : Stack) : Checked AggregateSite → State → Prop where
  | error : AggregateInit i form xs k vs (.error f) (checked i (.error f))
  | excess {s : AggregateSite} : s.record.fields.length < xs.length →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "excess aggregate initializers")))
  | full {s : AggregateSite} : xs.length = s.record.fields.length →
      Elements s.obj s.record.fields xs code →
      AggregateInit i form xs k vs (.ok s) (.live
        (s.setup ++ code ++ .register (s.record.dtor.getD "") s.obj :: k) vs s.memory)
  | omitted {s : AggregateSite} : xs.length < s.record.fields.length →
      Elements s.obj s.record.fields xs code →
      s.record.aggregateTails.lookup (form, xs.length) = some tail →
      tail.map Prod.fst = s.record.fields.drop xs.length →
      AggregateInit i form xs k vs (.ok s) (.live
        (s.setup ++ code ++ .defaults i s.obj tail :: .register (s.record.dtor.getD "") s.obj :: k)
        vs s.memory)
  | missing {s : AggregateSite} : xs.length < s.record.fields.length →
      s.record.aggregateTails.lookup (form, xs.length) = none →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "missing aggregate default initializers")))
  | mismatch {s : AggregateSite} : xs.length < s.record.fields.length →
      s.record.aggregateTails.lookup (form, xs.length) = some tail →
      tail.map Prod.fst ≠ s.record.fields.drop xs.length →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "incorrect aggregate default fields")))

def assembleAggregate (i : Info) (form : AggregateForm) (xs : List Expr) (k : Code)
    (vs : Stack) : Checked AggregateSite → State
  | .error f => checked i (.error f)
  | .ok s =>
    if s.record.fields.length < xs.length then
      checked i (.error (.unsupported "excess aggregate initializers"))
    else
      let pre := s.setup ++ explicitElements s.obj s.record.fields xs
      let next := Instr.register (s.record.dtor.getD "") s.obj :: k
      if xs.length = s.record.fields.length then .live (pre ++ next) vs s.memory
      else match s.record.aggregateTails.lookup (form, xs.length) with
        | none => checked i (.error (.unsupported "missing aggregate default initializers"))
        | some tail =>
          if tail.map Prod.fst = s.record.fields.drop xs.length then
            .live (pre ++ .defaults i s.obj tail :: next) vs s.memory
          else checked i (.error (.unsupported "incorrect aggregate default fields"))

theorem aggregateInit_iff :
    AggregateInit i form xs k vs result t ↔ assembleAggregate i form xs k vs result = t := by
  constructor
  · intro h
    cases h with
    | error => rfl
    | excess lt => simp only [assembleAggregate, ite_eq_left lt]
    | full eq fields =>
      simp only [assembleAggregate, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq eq)), ite_eq_left eq, (elements_iff.mp fields).2]
    | omitted lt fields found suffix =>
      simp only [assembleAggregate, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt)), ite_eq_right (Nat.ne_of_lt lt),
        (elements_iff.mp fields).2, found, ite_eq_left suffix]
    | missing lt missing =>
      simp only [assembleAggregate, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt)), ite_eq_right (Nat.ne_of_lt lt), missing]
    | mismatch lt found wrong =>
      simp only [assembleAggregate, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt)), ite_eq_right (Nat.ne_of_lt lt),
        found, ite_eq_right wrong]
  · rintro rfl
    cases result with
    | error => exact .error
    | ok s =>
      simp only [assembleAggregate]
      split
      · exact .excess ‹_›
      next bound =>
        have fields := (elements_iff (obj := s.obj) (fs := s.record.fields) (xs := xs)).mpr ⟨Nat.le_of_not_lt bound, rfl⟩
        split
        · exact .full ‹_› fields
        next ne =>
          have lt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt bound) ne
          split
          · exact .missing lt ‹_›
          · split
            · exact .omitted lt fields ‹_› ‹_›
            · exact .mismatch lt ‹_› ‹_›

end Theseus
