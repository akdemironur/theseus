import Theseus.Framework.RangeMode
import Theseus.Framework.Store
import Theseus.Framework.Settle

/-! An indexed specification and a checked loop annotation. The state type
is chosen by the user. A proposed step has to account for the observed word,
the actual exit and memory, and all resources returned to the continuation. -/
noncomputable section
namespace Theseus.Framework.VC
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Effects (α : Type) where
  requires : α → Memory → Prop
  own : GName → α → Memory → Assertion
  permits : α → α → Prop
  normal : α → α → Exit → Prop
  exceptional : α → α → ExceptionObject → Prop
  footprint : α → Memory → α → Memory → Prop
  events : α → α → Word → Prop
  budget : α → Nat
  charge : α → α → Nat

namespace Effects
variable {α : Type} {p : Program} {γ : GName} {m out : Memory} {x y : α}
  {word : Word} {e : Exit}

def outcome (S : Effects α) (x y : α) : Exit → Prop
  | .raised ex => S.exceptional x y ex
  | other => S.normal x y other

def post (S : Effects α) (γ : GName) (x : α) (m : Memory) : Ensures :=
  fun e out w => iprop(∃ y, ⌜S.permits x y ∧ S.outcome x y e ∧
    S.footprint x m y out ∧ S.events x y w ∧ S.charge x y ≤ S.budget x ∧
    out.blocks.size = m.blocks.size + S.charge x y⌝ ∗ S.own γ y out)

/-- A relational contract quantified over the caller and its independent frame.
The first argument may be a selected statement, call or expression. -/
def verifies (S : Effects α) (p : Program) (start : Code → Stack → Memory → State) : Prop :=
  ∀ γ x m, S.requires x m → m.blocks.size + S.budget x ≤ 2^31 →
    ∀ k vs, Rule γ p (start k vs m) m (S.own γ x m) k vs (S.post γ x m)

def statement (S : Effects α) {d : Definition p} (s : Position d) :=
  S.verifies p (fun k vs m => .live (.exec s.statement :: k) vs m)

def expression (S : Effects α) (p : Program) (r : Expr) :=
  S.verifies p (fun k vs m => .live (.eval r :: k) vs m)

/-- Use this after `cpp_settle`. The state witness must describe both
the returned resources and the complete observation. -/
theorem finish {S : Effects α} {R : Assertion} (y : α)
    (restore : R ⊢ S.own γ y out)
    (transition : S.permits x y) (result : S.outcome x y e)
    (footprint : S.footprint x m y out) (events : S.events x y word)
    (budget : S.charge x y ≤ S.budget x)
    (cost : out.blocks.size = m.blocks.size + S.charge x y) :
    R ⊢ S.post γ x m e out word := by
  refine BIBase.Entails.trans restore ?_
  unfold post
  iintro H
  iexists y
  iframe
  ipureintro
  exact ⟨transition,result,footprint,events,budget,cost⟩

/-- Execute an assignment to an owned integer. Keep all premises about
which transition occurred outside this rule. They mention the exact
memory supplied by the write and the same mutable slot. -/
theorem store (S : Effects α) {a : Addr} {g : Nat} {old value : Int}
    {i : Info} {l r : Expr} (lookup : Designates p m l a)
    (read : Eval p r m (.num value) m)
    (after : ∀ (b : Block), Slot m a b g .int .live (.num old) →
      integer γ a g value ⊢ S.post γ x m .fall (put m a b (.num value)) []) :
    Statement γ p (.eval (.binary i "=" l r)) m (integer γ a g old) (S.post γ x m) := by
  intro k vs
  apply Rule.inspect agreement
  rintro ⟨b,h⟩
  exact settle .fall (Exec.discard (eval_assign read (lookup _ _ _ h) h) k vs)
    (Indexed.write h trivial) (after b h)

end Effects

open Buffer

variable {α : Type} {p : Program} {c : Input} {env : Env} {xs : List Int}
  {test : Expr} {step : Stmt} {n : Nat} {Q : PostState} {ss : List Stmt}

/-- A witness for the next abstract state discharges five independent
conditions. Include every private slot in the cumulative cost. -/
def Preserves (ann : Loop α) (base : Env) (a : α) : PostState :=
  fun ρ n ys => ∃ b, ann.valid b ∧ ann.rank b < ann.rank a ∧
      ρ = fill (ann.locals b) base ∧ n = ann.slots b ∧ ys = ann.data b

theorem advance {ann : Loop α} {base : Env} {a : α} (b : α)
    (preservation : ann.valid b) (progress : ann.rank b < ann.rank a)
    (locals : env = fill (ann.locals b) base) (cost : n = ann.slots b)
    (footprint : xs = ann.data b) : Preserves ann base a env n xs :=
  ⟨b,preservation,progress,locals,cost,footprint⟩

/-- `pos` carries lookup in the selected source definition. The equality
identifies the actual current command including the guard and entire body.
A label cannot silently annotate a different loop. -/
theorem loop {d : Definition p} (pos : Position d) (ann : Loop α) (start : α)
    (anchor : pos.statement = .loop test step .skip true)
    (initiation : ann.valid start) (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (footprint : xs = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (Preserves ann env s))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n xs (.loop test step .skip true :: ss) Q := by
  have selected : Runs p c env n xs (pos.statement :: ss) Q := by
    rw [anchor]
    exact Runs.annotate ann start initiation locals cost footprint guard body exit
  rw [anchor] at selected
  exact selected

end Theseus.Framework.VC
