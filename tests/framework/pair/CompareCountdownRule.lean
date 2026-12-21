import AccumulatorPublic

/-! The private methods know only the stored integer r. They need not
    return a unique reply. The public contract is deterministic, so every
    offered reply must agree. A method's exact slot charge also determines
    the room premise passed to it. -/
noncomputable section
namespace Accumulator.Comparison
open Theseus Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Model where
  allows : Int → Bool
  debit : Int → Int
  replies : Int → List Int
  reads : Int → Int
  writes : Int → Bool
  slots : Nat

variable {S : Type} {p : Program} {a g : String} {V : View S} {d : Model} {f : Int → Int}

def encode (V : View S) (f : Int → Int) : View S :=
  { V with own := fun γ s n => V.own γ s (f n) }

def answer (n : Int) := if n = 10 then 0 else (1 : Int)

theorem reply (n : Int) : Value.num (answer n) = response n := by
  unfold answer response
  split <;> rfl

structure Laws (d : Model) (f : Int → Int) : Prop where
  exactCost : d.slots = 1
  input : ∀ n, Bound n → d.allows (f n) = true
  advance : ∀ n, Bound n → d.debit (f n) = f (next n)
  total : ∀ n, Bound n → d.replies (f n) ≠ []
  output : ∀ n, Bound n → ∀ z ∈ d.replies (f n), z = answer n
  observer : ∀ n, Bound n → d.reads (f n) = n
  footprint : ∀ n, Bound n → d.writes (f n) = true → n ≠ 10

structure Methods (p : Program) (a g : String) (V : View S) (d : Model) : Prop where
  advance : ∀ γ m s r i k vs, V.supports m s → d.allows r = true → Object.Ordinary k →
    m.blocks.size + d.slots ≤ 2^31 →
    Rule γ p (.live (.invoke i a [0] :: k) (.ptr (V.loc s) :: vs) m) m (V.own γ s r) k vs
      (fun e out word => iprop(⌜(∃ z ∈ d.replies r, e = .value (.num z)) ∧ word = [] ∧
        V.supports out s ∧ Changes m out d.slots (fun j => d.writes r = true ∧ V.writes s j)⌝ ∗
        V.own γ s (d.debit r)))
  get : ∀ γ m s r i k vs, V.supports m s → d.allows r = true → Object.Ordinary k →
    m.blocks.size + d.slots ≤ 2^31 →
    Rule γ p (.live (.invoke i g [0] :: k) (.ptr (V.loc s) :: vs) m) m (V.own γ s r) k vs
      (fun e out word => iprop(⌜e = .value (.num (d.reads r)) ∧ word = [] ∧
        V.supports out s ∧ Changes m out d.slots (fun _ => False)⌝ ∗ V.own γ s r))

theorem install (methods : Methods p a g V d) (laws : Laws d f) :
    Spec p a g (encode V f) := by
  constructor
  · intro γ m s n i k vs ready bound ok room
    have act := methods.advance γ m s (f n) i k vs ready (laws.input n bound) ok
      (by rw [laws.exactCost]; exact room)
    refine act.consequence .rfl ?_
    intro e out word
    dsimp only [result,encode]
    iintro ⟨%facts,H⟩
    obtain ⟨⟨z,mem,rfl⟩,rfl,support,change⟩ := facts
    rw [laws.exactCost] at change
    rw [← laws.advance n bound]
    iframe H
    ipureintro
    exact ⟨by rw [laws.output n bound z mem,reply],rfl,next_bound bound,support,
      change.widen (fun _ h => ⟨laws.footprint n bound h.1,h.2⟩)⟩
  · intro γ m s n i k vs ready bound ok room
    have act := methods.get γ m s (f n) i k vs ready (laws.input n bound) ok
      (by rw [laws.exactCost]; exact room)
    refine act.consequence .rfl ?_
    intro e out word
    dsimp only [result,encode]
    iintro ⟨%facts,H⟩
    obtain ⟨rfl,rfl,support,change⟩ := facts
    rw [laws.exactCost] at change
    iframe H
    ipureintro
    exact ⟨by rw [laws.observer n bound],rfl,bound,support,change⟩

#print axioms reply
#print axioms install
end Accumulator.Comparison
