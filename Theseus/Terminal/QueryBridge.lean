import Theseus.Terminal.CountWhere

/-! Keep the public query theorem on the execution model. The generated
proof builds the automation's read-only view from the stated memory
conditions, then projects its segment to all modeled executions. -/
namespace Theseus.Terminal.QueryBridge

inductive Crossing where
  | ge | gt | le | lt | eq | ne
  deriving BEq

def Crossing.hit (op : Crossing) (key total : Int) : Bool :=
  match op with
  | .ge => total ≥ key
  | .gt => total > key
  | .le => total ≤ key
  | .lt => total < key
  | .eq => decide (total = key)
  | .ne => decide (total ≠ key)

end Theseus.Terminal.QueryBridge

namespace Theseus.Terminal.Query
open Lean (Json toJson)

inductive Extremum where
  | minimum | maximum
  deriving BEq

def Extremum.value (op : Extremum) (xs : List Int) (seed : Int) : Int :=
  match op with
  | .minimum => xs.foldl min seed
  | .maximum => xs.foldl max seed

/-- A value selected from the elements needs a nonempty input.
    The unused logical key plays no role in the signed domain. -/
def Extremum.unseeded? (op : Extremum) (xs : List Int) : Option Int := do
  let first ← xs.head?
  guard (xs.length ≤ 2147483647 && xs.all fun x => -2147483648 ≤ x && x ≤ 2147483647)
  return op.value xs first

/-- Keep the raw sum at each endpoint for the machine-integer check.
    Only the next iteration may discard an unhelpful suffix. -/
def Extremum.subarray? (kind : Extremum) (nonempty : Bool) (xs : List Int) : Option Int := do
  let fits := fun x : Int => -2147483648 ≤ x && x ≤ 2147483647
  guard (xs.length ≤ 2147483647 && xs.all fits && (!nonempty || !xs.isEmpty))
  let pick : Int → Int → Int := match kind with
    | .minimum => min
    | .maximum => max
  let sums := xs.scanl (fun acc x => pick 0 acc + x) 0
  guard (sums.all fits)
  return sums.tail.foldl pick (if nonempty then xs.headD 0 else 0)

/-- A position, including the tie rule. Zero is the past-the-end
    position on an empty slice, never a license to read the first cell. -/
structure ArgExtremum where
  kind : Extremum
  last : Bool
  deriving BEq

def ArgExtremum.name (mode : ArgExtremum) : String :=
  (if mode.kind == .minimum then "argmin-" else "argmax-") ++
    (if mode.last then "last" else "first")

def Extremum.better (kind : Extremum) (ties : Bool) (x y : Int) : Bool :=
  match kind, ties with
  | .minimum, false => x < y
  | .minimum, true => x ≤ y
  | .maximum, false => x > y
  | .maximum, true => x ≥ y

def ArgExtremum.better (mode : ArgExtremum) := mode.kind.better mode.last

/-- Sum queries expose the earliest optimal window as evidence. Only
    position queries distinguish a later window with the same score. -/
inductive WindowMode where
  | minimum | maximum
  | index (position : ArgExtremum)
  | first (comparison : QueryBridge.Crossing)
  deriving BEq

private def WindowMode.improve (mode : WindowMode) (x y : Int) : Bool :=
  match mode with
  | .minimum => x < y
  | .maximum => x > y
  | .index position => position.better x y
  | .first _ => false

def WindowMode.indexed : WindowMode → Bool
  | .index _ | .first _ => true
  | _ => false

/-- A winning full window or the partial interval at the first failed
    arithmetic operation. The right endpoint is exclusive. -/
structure WindowWitness where
  start : Nat
  endExclusive : Nat
  sum : Int

def WindowWitness.overflow (w : WindowWitness) : Bool :=
  w.sum < -2147483648 || 2147483647 < w.sum

private inductive WindowScan where
  | invalid
  | short
  | winner (w : WindowWitness)
  | failed (w : WindowWitness) (index : Nat) (accumulator operand : Int) (operator : String)

/-- Evict before adding. A subtraction can overflow even when the
    completed sums on either side fit. A short input still evaluates
    every prefix. The lagging cursor advances only on eviction. -/
private def windowScan (mode : WindowMode) (xs : List Int) (key : Int) : WindowScan := Id.run do
  unless 1 ≤ key && key ≤ 2147483647 && xs.length ≤ 2147483647 &&
      xs.all (fun x => -2147483648 ≤ x && x ≤ 2147483647) do return .invalid
  let width := key.toNat
  let mut lag := xs
  let mut total : Int := 0
  let mut best : Option WindowWitness := none
  for (x, i) in xs.zipIdx do
    let start := i + 1 - width
    if width ≤ i then
      let old :: rest := lag | return .invalid
      let kept : WindowWitness := ⟨start, i, total - old⟩
      if kept.overflow then return .failed kept i total old "-"
      lag := rest
      total := kept.sum
    let next : WindowWitness := ⟨start, i + 1, total + x⟩
    if next.overflow then return .failed next i total x "+"
    total := next.sum
    if width ≤ i + 1 then
      if let .first comparison := mode then
        if comparison.hit 0 total then return .winner next
        continue
      if best.all (fun w => mode.improve total w.sum) then
        best := some next
  let some w := best | return .short
  return .winner w

def WindowMode.answer? (mode : WindowMode) (xs : List Int) (key : Int) : Option Int :=
  match windowScan mode xs key with
  | .short => some (if mode.indexed then -1 else 0)
  | .winner w => some (if mode.indexed then Int.ofNat w.start else w.sum)
  | .invalid | .failed .. => none

def WindowMode.windowWitness? (mode : WindowMode) (xs : List Int) (key : Int) : Option WindowWitness :=
  match windowScan mode xs key with
  | .winner w | .failed w .. => some w
  | .invalid | .short => none

def WindowMode.windowOverflow? (mode : WindowMode) (xs : List Int) (key : Int) : Option Json := do
  let .failed w i acc operand op := windowScan mode xs key | none
  return Json.mkObj [("index",toJson i), ("accumulator",toJson acc), ("operand",toJson operand),
    ("operator",toJson op), ("exactResult",toJson (toString w.sum)), ("prefix",toJson (xs.take (i+1)))]

end Theseus.Terminal.Query

namespace Theseus.Terminal.QueryBridge

/-- The modeled argument stack follows the declaration order. The logical
    key remains available to the specification even for a two-argument call. -/
def invocationOrder (keyed : Bool) : String :=
  if keyed then "[0, 1, 2]" else "[0, 1]"

private def claim (keyed : Bool) := s!"def Claim (p : Program) : Prop :=
  (∃ xs key, allowed xs key) ∧
  (∀ xs key, allowed xs key → ∃ m a stack, callReady m a xs key {invocationOrder keyed} stack []) ∧
  ∀ (m : Memory) (a : Addr) (xs : List Int) (key : Int)
      (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
      allowed xs key → callReady m a xs key order stack vs →
      let answer : Int := objective xs key
      (-2147483648 : Int) ≤ answer ∧ answer ≤ 2147483647 ∧
      ∃ out : Memory, preservesCaller m out ∧
        Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
          (.live k (.num answer :: vs) out) (fun x y => RollbackTrace.observe x y = [])
"

private def resultType (signed : Bool) : String := if signed then "Int" else "Nat"

private def expectedPrefix (signed : Bool) : String := s!"def expectedValue : {resultType signed} := "

private def inRange (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

inductive Excursion where
  | rise | drop
  deriving BEq

/-- Track extrema through the current endpoint. In the opposite
    direction the endpoint itself contributes a zero difference. -/
def Excursion.answer? (kind : Excursion) (xs : List Int) (key : Int) : Option Int := do
  guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
  let gaps := match kind with
    | .rise => List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail
    | .drop => List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail
  guard (gaps.all inRange)
  return gaps.foldl max 0

/-- Only the additions through the first hit execute. Compute with
    mathematical integers first, then check that exact prefix. -/
def Crossing.answer? (op : Crossing) (xs : List Int) (key : Int) : Option Int := do
  guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
  let sums := (xs.scanl (· + ·) 0).tail
  let i := sums.findIdx (op.hit key)
  guard ((sums.take (i+1)).all inRange)
  return if i < sums.length then (i : Int) else -1

inductive Distance where
  | deviation | variation
  deriving BEq

/-- Each nonnegative contribution is bounded by the complete total.
    The generated proof discharges the intermediate arithmetic as well. -/
def Distance.answer? (mode : Distance) (xs : List Int) (key : Int) : Option Int := do
  guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
  let gaps := match mode with
    | .deviation => xs.map (· - key)
    | .variation => List.zipWith (· - ·) xs (key :: xs)
  let total := (gaps.map fun d => max d (-d)).sum
  guard (total ≤ 2147483647)
  return total

inductive Arithmetic where
  | sum | product | balanceMin | balanceMax
  deriving BEq

/-- Sharing this check keeps interview predictions and archived witnesses
    on the same domain. The scan includes the seed and the final result. -/
def Arithmetic.answer? (kind : Arithmetic) (xs : List Int) (key : Int) : Option Int := do
  guard (xs.length ≤ 2147483647 && xs.all inRange)
  let combine : Int → Int → Int := match kind with
    | .sum | .balanceMin | .balanceMax => (· + ·)
    | .product => (· * ·)
  let values := xs.scanl combine key
  guard (values.all inRange)
  match kind with
  | .balanceMin => return values.foldl min key
  | .balanceMax => return values.foldl max key
  | .sum | .product => values.getLast?

def seededSum? := Arithmetic.answer? .sum
def seededProduct? := Arithmetic.answer? .product

inductive Flag where
  | filtered (scan : Query.Scan) (clauses : List Query.CountWhere.Clause)
  | order (op : Query.CountWhere.Op) (every : Bool)

def Flag.answer (flag : Flag) (xs : List Int) (key : Int) : Nat :=
  match flag with
  | .filtered scan cs => Query.CountWhere.answer scan cs xs key
  | .order op every => Query.CountWhere.orderFlag op every xs

abbrev Index := Query.CountWhere.IndexKind × List Query.CountWhere.Clause

/-- Keep the original definitions, examples and parameter order. Pin the
    actual mismatch in the statement so even a different proof must
    establish this particular input and both results. -/
def refutation? (original digest : String) (xs : List Int) (key expected observed : Int)
    (signed : Bool := false) (arithmetic : Option Arithmetic := none)
    (sumWhere : Option (List Query.CountWhere.Clause) := none)
    (flag : Option Flag := none)
    (indexWhere : Option Index := none) (keyed : Bool := true)
    (unseeded : Option Query.Extremum := none)
    (subarray : Option (Query.Extremum × Bool) := none)
    (excursion : Option Excursion := none) (window : Option Query.WindowMode := none)
    (distance : Option Distance := none) (crossing : Option Crossing := none) : Option String := do
  if let some mode := crossing then
    guard (signed && keyed && distance.isNone && window.isNone && excursion.isNone && unseeded.isNone &&
      subarray.isNone && arithmetic.isNone && sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (mode.answer? xs key == some expected)
  else if let some mode := distance then
    guard (signed && keyed && window.isNone && excursion.isNone && unseeded.isNone && subarray.isNone &&
      arithmetic.isNone && sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (mode.answer? xs key == some expected)
  else if let some kind := window then
    guard (signed && keyed && excursion.isNone && unseeded.isNone && subarray.isNone &&
      arithmetic.isNone && sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (kind.answer? xs key == some expected)
  else if let some kind := excursion then
    guard (signed && keyed && unseeded.isNone && subarray.isNone && arithmetic.isNone &&
      sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (kind.answer? xs key == some expected)
  else if let some (kind, nonempty) := subarray then
    guard (signed && unseeded.isNone && arithmetic.isNone && sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (kind.subarray? nonempty xs == some expected)
  else if let some kind := unseeded then
    guard (signed && arithmetic.isNone && sumWhere.isNone && flag.isNone && indexWhere.isNone)
    guard (kind.unseeded? xs == some expected)
  else if let some (kind, cs) := indexWhere then
    guard (signed && arithmetic.isNone && sumWhere.isNone && flag.isNone)
    guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
    guard (expected == kind.answer cs xs key)
  else if let some mode := flag then
    -- Universal quantification returns one even on an empty list.
    guard (!signed && arithmetic.isNone && sumWhere.isNone)
    if let .filtered scan _ := mode then guard (Query.flagScans.contains scan)
    guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
    guard (expected == Int.ofNat (mode.answer xs key))
  else if let some cs := sumWhere then
    guard (signed && arithmetic.isNone && Query.CountWhere.sumAnswer? cs xs key == some expected)
  else if let some kind := arithmetic then
    guard (signed && kind.answer? xs key == some expected)
  else if signed then
    -- A seeded extremum must select the seed or an element.
    guard (inRange expected && (key :: xs).contains expected)
  else
    guard (0 ≤ expected && expected ≤ xs.length)
  let originalClaim := claim keyed
  let suffix := originalClaim ++ "\nend App\n"
  let pre ← original.dropSuffix? suffix
  return pre.toString ++ (originalClaim.replace "def Claim (" "def Expected (") ++
    s!"
-- Refutation of reviewed query {digest}
def input : List Int := {xs}
def queryKey : Int := {key}
{expectedPrefix signed}{expected}
def observedValue : Int := {observed}

def Claim (p : Program) : Prop :=
  (¬ Expected p) ∧ allowed input queryKey ∧
  objective input queryKey = expectedValue ∧ observedValue ≠ (expectedValue : Int) ∧
  ∃ m a stack, callReady m a input queryKey {invocationOrder keyed} stack [] ∧
    Reaches p .all
      (.live [.invoke ⟨.int, .prvalue, \"regression\"⟩ symbol {invocationOrder keyed}] stack m)
      (.final (.normal observedValue))

end App
"

/- Parse only the four generated literals. Accept them only if rebuilding
   the entire negative theorem gives exactly the archived statement. -/
def witness? (original digest statement : String) (signed : Bool := false)
    (arithmetic : Option Arithmetic := none) (sumWhere : Option (List Query.CountWhere.Clause) := none)
    (flag : Option Flag := none) (indexWhere : Option Index := none) (keyed : Bool := true)
    (unseeded : Option Query.Extremum := none)
    (subarray : Option (Query.Extremum × Bool) := none)
    (excursion : Option Excursion := none) (window : Option Query.WindowMode := none)
    (distance : Option Distance := none) (crossing : Option Crossing := none) :
    Option (List Int × Int × Int × Int) := do
  let [_, tail] := statement.splitOn s!"\n-- Refutation of reviewed query {digest}\n" | none
  let input :: key :: expected :: observed :: _ := tail.splitOn "\n" | none
  guard (input.length ≤ 256 && [key, expected, observed].all (·.length ≤ 64))
  let items ← (← input.dropPrefix? "def input : List Int := [").dropSuffix? "]"
  let xs ← if items.isEmpty then pure [] else (items.toString.splitOn ", ").mapM String.toInt?
  let key ← (← key.dropPrefix? "def queryKey : Int := ").toString.toInt?
  let expected ← (← expected.dropPrefix? (expectedPrefix signed)).toString.toInt?
  let observed ← (← observed.dropPrefix? "def observedValue : Int := ").toString.toInt?
  guard (xs.length ≤ 16 && (key :: xs).all inRange && observed != expected)
  guard (refutation? original digest xs key expected observed signed arithmetic sumWhere flag indexWhere keyed
    unseeded subarray excursion window distance crossing == some statement)
  return (xs, key, expected, observed)

/-- `values` lists the modeled arguments in declaration order. -/
def spec (slots : Nat) (values : String) (keyed : Bool := true) : String :=
  let keyBinder := if keyed then "key" else "_"
  s!"
def privateSlots : Nat := {slots}

def arguments (a : Addr) (xs : List Int) ({keyBinder} : Int) : Stack := [{values}]

-- An empty slice needs no live cells and may start at null.
def liveInput (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  ∀ (j : Nat) (x : Int), xs[j]? = some x →
    ∃ b : Block, a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧
      a.index + j < b.size ∧ b.ty = some .int ∧
      Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x ∧ b.elements = none

def preservesCaller (m out : Memory) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → m.blocks[j]? = out.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none)

def callReady (m : Memory) (a : Addr) (xs : List Int) (key : Int)
    (order : List Nat) (stack vs : Stack) : Prop :=
  m.constantFloor = none ∧ a.block < m.blocks.size ∧ liveInput m a xs ∧
  m.blocks.size + privateSlots ≤ 2^31 ∧ gather order stack = (arguments a xs key, vs)

" ++ claim keyed

def proof (signed : Bool := false) (flag : Option Flag := none)
    (indexWhere : Option Index := none) (keyed : Bool := true)
    (requiresNonempty : Bool := false) (window : Option Query.WindowMode := none)
    (crossing : Option Crossing := none) : String :=
  let emptyKey := if window.isSome then "1" else "0"
  let empty := match indexWhere, flag with
    | some (kind, cs), _ => s!"({kind.answer cs [] 0})"
    | none, some mode => toString (mode.answer [] 0)
    | none, none => if crossing.isSome || window.any Query.WindowMode.indexed then "(-1)" else "0"
  let emptyProof := if requiresNonempty then
      "theorem Audit.emptyExcluded (key : Int) : ¬ allowed [] key := by unfold allowed; decide"
    else s!"theorem Audit.empty : ReturnsOn [] {emptyKey} {empty} :=
  Audit.allCalls [] {emptyKey} (by unfold allowed; decide)"
  s!"
theorem ready (xs : List Int) (key : Int) :
    callReady (Witness.caller xs) Witness.base xs key {invocationOrder keyed}
      (arguments Witness.base xs key).reverse [] :=
  ⟨rfl, by change 1 < 2; decide, Witness.live xs,
    by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

theorem result : Claim program := by
  refine ⟨⟨_, _, nonempty⟩, fun xs key _ => ⟨_, _, _, ready xs key⟩, ?_⟩
  intro m a xs key i k vs order stack valid premises
  obtain ⟨runtime, within, live, room, gathered⟩ := premises
  let view : View := ⟨m, a, xs, runtime, within, by
    intro j x h
    obtain ⟨b, nz, present, bound, ty, phase, stored, scalar⟩ := live j x h
    exact ⟨b, b.generation,
      ⟨nz, present, bound, ty, rfl, phase, stored, trivial, runtime⟩, scalar⟩⟩
  obtain ⟨fits, out, frame, run⟩ := correct view key valid room i k vs order stack gathered
  exact ⟨fits.1, fits.2, out,
    ⟨frame.visible.scopes, frame.size, frame.same, frame.visible.retired⟩, run.sound⟩

-- Realize every premise of result on a particular caller and argument order.
def ReturnsOn (xs : List Int) (key : Int) (n : {resultType signed}) : Prop :=
  ∃ out : Memory, preservesCaller (Witness.caller xs) out ∧
    Behavior.MustReach program
      (.live [.invoke ⟨.int, .prvalue, \"query\"⟩ symbol {invocationOrder keyed}]
        (arguments Witness.base xs key).reverse (Witness.caller xs))
      (.live [] [.num n] out) (fun x y => RollbackTrace.observe x y = [])

theorem Audit.allCalls (xs : List Int) (key : Int) (valid : allowed xs key) :
    ReturnsOn xs key (objective xs key) := by
  exact (result.2.2 (Witness.caller xs) Witness.base xs key ⟨.int, .prvalue, \"query\"⟩
    [] [] {invocationOrder keyed} (arguments Witness.base xs key).reverse valid (ready xs key)).2.2

{emptyProof}

theorem Audit.duplicates : ReturnsOn [2, 2] 2 (objective [2, 2] 2) :=
  Audit.allCalls [2, 2] 2 (by unfold allowed; decide)
" ++ match flag with
    | some (.order op true) => Query.CountWhere.pairwiseProof op
    | _ => ""

end Theseus.Terminal.QueryBridge
