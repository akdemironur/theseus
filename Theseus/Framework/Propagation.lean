import Theseus.Framework.Occurrence

/-! A finite abstract domain for progress and consumed slots. The
coordinate is relative to the start, including when a source counter
counts down. Neither allocation permissions nor an accumulator equation
is inferred from numeric examples. Keep those in the concrete relation. -/
namespace Theseus.Framework.Propagation

structure Profile where
  (pace fee : Nat)
  early : Bool := false
  deriving Repr, DecidableEq

/-- One ghost iteration index. Goal-specific projections relate x and
paid to the actual counters, remaining suffixes and block sizes. -/
structure Point where
  (size x tick paid : Nat)
  deriving Repr, DecidableEq

def start (n : Nat) : Point := ⟨n,0,0,0⟩
def move (p : Profile) (v : Point) : Point :=
  ⟨v.size,v.x+p.pace,v.tick+1,v.paid+p.fee⟩
def rank (v : Point) := v.size-v.x

/-- Distinct successors even where their numeric summaries coincide.
A caller must supply the physical relation on the matching alternative.
The scan pays 3+1 on a back edge, 2 at end, and 3 on a hit. -/
inductive Branch
  | back | exhausted | found
  deriving DecidableEq, Repr

def allowed (p : Profile) (v : Point) : Branch → Prop
  | .back => v.x < v.size
  | .exhausted => v.size ≤ v.x
  | .found => p.early = true ∧ v.x < v.size

def charge (p : Profile) : Branch → Nat
  | .back => p.fee
  | .exhausted => if p.early then 2 else 0
  | .found => 3

inductive Atom where
  | positive
  | exactEnd
  | cap (slack : Nat)
  | stride (slope : Nat)
  | slots (slope : Nat)
  deriving Repr, DecidableEq

def Atom.test (v : Point) : Atom → Bool
  | .positive => decide (0 < v.x)
  | .exactEnd => decide (v.size ≤ v.x → v.x = v.size)
  | .cap c => decide (v.x ≤ v.size + c)
  | .stride a => decide (v.x = a * v.tick)
  | .slots b => decide (v.paid = b * v.tick)

def pool : List Atom := [.positive,.exactEnd] ++ (List.range 5).map Atom.cap ++
  (List.range 5).map Atom.stride ++ (List.range 5).map Atom.slots

def holds (facts : List Atom) (v : Point) : Prop := ∀ f ∈ facts, f.test v = true
def accepts (facts : List Atom) (v : Point) : Bool := facts.all (Atom.test v)

/-- First differences of the affine forms x - a*k and paid - b*k.
An equality must hold initially and have zero difference on a back edge.
A relative upper bound is transferred through x < size and x' = x+d. -/
def preserved (p : Profile) : Atom → Bool
  | .positive => false
  | .exactEnd => decide (p.pace ≤ 1)
  | .cap c => decide (p.pace ≤ c+1)
  | .stride a => a == p.pace
  | .slots b => b == p.fee

private def branchwise (p : Profile) := pool.filter (preserved p)

/-- The second interval uses either an absolute upper bound or just the
relative bound. No finite cap on the size of a runtime allocation is
needed to reach a fixed point. -/
inductive Upper
  | finite (x : Nat)
  | relative
  deriving Repr, DecidableEq

def Upper.covers (u : Upper) (p : Profile) (v : Point) : Prop :=
  v.x ≤ v.size + (p.pace-1) ∧ match u with
    | .finite b => v.x ≤ b
    | .relative => True

def image (p : Profile) : Upper → Upper
  | .finite b => .finite (b+p.pace)
  | .relative => .relative

def widen (p : Profile) (round : Nat) (before : Upper) : Upper :=
  match image p before with
  | .relative => .relative
  | .finite y =>
    if round = 2 then .finite (max y (4*p.pace))
    else if round = 4 then .finite (max y (8*p.pace))
    else if round = 8 then .relative
    else .finite y

structure Box where
  upper : Upper
  facts : List Atom
  deriving Repr, DecidableEq

private def round (p : Profile) (wide : Bool) (i : Nat) (box : Box) : Box :=
  ⟨if wide then widen p i box.upper else image p box.upper,box.facts.filter (preserved p)⟩

private def iterate (p : Profile) (wide : Bool) : Nat → Box
  | 0 => ⟨.finite 0,pool.filter (Atom.test (start 0))⟩
  | i+1 => round p wide (i+1) (iterate p wide i)

/-- The deletion arm uses a one-element start, one legal back edge and
its exhausted head. Counterexamples are in this numeric abstraction. -/
inductive Stage
  | initiation | step | final
  deriving Repr, DecidableEq

def trial (p : Profile) (a : Atom) : Stage → Bool
  | .initiation => a.test (start 1)
  | .step => if a = .exactEnd then true else a.test (move p (start 1))
  | .final => if a = .exactEnd then a.test (move p (start 1)) else true

def deletion (p : Profile) : List Atom :=
  [Stage.initiation,.step,.final].foldl
    (fun bank stage => bank.filter (fun a => trial p a stage)) pool

def conjunction (p : Profile) : List Atom :=
  pool.filter (fun a => a.test (start 1) && a.test (move p (start 1)))

/-- Positive, implication and exclusion examples on the same variables.
One actual move from length one is required. A purported move from an
empty range is forbidden, even with correct slopes. -/
def constraints (p : Profile) (facts : List Atom) : Bool :=
  accepts facts (start 1) &&
  (!accepts facts (start 1) || accepts facts (move p (start 1))) &&
  !accepts facts (move p (start 0))

private def combinations : List (List Atom) :=
  (List.range 5).flatMap fun slack => (List.range 5).flatMap fun a =>
    (List.range 5).map fun b => [.cap slack,.stride a,.slots b]

def constrained (p : Profile) := combinations.find? (constraints p)

inductive Method
  | deletion | branch | widening | conjunction | constrained
  deriving Repr, DecidableEq

private def methods := [Method.deletion,.branch,.widening,.conjunction,.constrained]

def propose (p : Profile) (mode : Method) (fuel : Nat := 8) : Option Box :=
  match mode with
  | .deletion => some ⟨.relative,deletion p⟩
  | .branch => some ⟨.relative,branchwise p⟩
  | .widening => some (iterate p true (min fuel 8))
  | .conjunction => some ⟨.relative,conjunction p⟩
  | .constrained => (constrained p).map (Box.mk .relative)

def required (p : Profile) : List Atom := [.cap (p.pace-1),.stride p.pace,.slots p.fee]

/-- Check induction independently of the candidate producer. Finite
upper bounds are residuals when the caller provides no size bound. -/
def check (p : Profile) (box : Box) : Bool :=
  decide (0 < p.pace) && decide (box.facts.length ≤ 128) && box.upper == .relative &&
  (required p).all (fun a => decide (a ∈ box.facts)) && box.facts.all (preserved p)

inductive Residual
  | outsideDomain | noCombination | unknownFuel (last : Upper) | failedInduction
  deriving Repr, DecidableEq

def infer (p : Profile) (mode : Method) (fuel : Nat := 8) : Except Residual Box := do
  unless p.pace ∈ List.range 5 && p.fee ∈ List.range 5 && p.pace > 0 do throw .outsideDomain
  let some box := propose p mode fuel | throw .noCombination
  unless box.upper = .relative do throw (.unknownFuel box.upper)
  unless check p box do throw .failedInduction
  return box

def report (root : Occurrence) (p : Profile) : String := Id.run do
  let mut rows := [s!"{root} {repr p} optional atoms={pool.length} triples={combinations.length}"]
  for m in methods do
    match infer p m with
    | .ok box => rows := rows ++ [s!"{repr m} {repr box.facts}"]
    | .error e => rows := rows ++ [s!"{repr m} residual={repr e}"]
  for i in [2,4,8] do
    rows := rows ++ [s!"iteration {i} plain={repr (iterate p false i).upper} widened={repr (iterate p true i).upper}"]
  for stage in [Stage.initiation,.step,.final] do
    rows := rows ++ [s!"{repr stage} violated {repr (pool.filter (fun a => !trial p a stage))}"]
  let remaining := combinations.filter (constraints p)
  return String.intercalate "\n" (rows ++ [s!"constraint survivors={repr remaining}"])

end Theseus.Framework.Propagation
