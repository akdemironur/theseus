import Theseus.Logic.IndexedRules

/-! Two incoming paths, one checked resumption. The code (including
    handlers), value stack and exit are common. Each path contributes
    its own family of stores, resources, observed word and slot charge.
    A packet cannot target a terminal state. -/
noncomputable section
namespace Theseus.Framework.Join
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- The two tags distinguish predecessors. Data under a tag accounts
    for parameters such as the new vector and remaining copy credits. -/
structure Site where
  code : Code
  stack : Stack
  exit : Exit
  data : Bool → Type
  cost : (tag : Bool) → data tag → Nat
  events : (tag : Bool) → data tag → Word
  valid : (tag : Bool) → data tag → Memory → Prop
  own : (tag : Bool) → data tag → Assertion

variable {j : Site} {γ : GName} {p : Program} {m out : Memory}
    {P : Assertion} {k ks : Code} {vs stack : Stack} {Q : Ensures}
    {s l r : State} {b : Bool}

/-- Exact indices for the injection at the end of an incoming edge.
    All physical facts, including phase, are about this very store. -/
structure At (j : Site) (m : Memory) (tag : Bool) (a : j.data tag)
    (e : Exit) (out : Memory) (w : Word) : Prop where
  exit : e = j.exit
  word : w = j.events tag a
  charge : out.blocks.size = m.blocks.size + j.cost tag a
  live : j.valid tag a out

def Site.arm (j : Site) (m : Memory) (tag : Bool) : Ensures := fun e out w =>
  iprop(∃ a : j.data tag, ⌜At j m tag a e out w⌝ ∗ j.own tag a)

def Site.packet (j : Site) (m : Memory) : Ensures := fun e out w =>
  iprop(∃ tag : Bool, j.arm m tag e out w)

def Edge (j : Site) (tag : Bool) (γ : GName) (p : Program) (s : State)
    (m : Memory) (P : Assertion) :=
  Rule γ p s m P j.code j.stack (j.arm m tag)

def Tail (j : Site) (γ : GName) (p : Program) (m : Memory)
    (k : Code) (vs : Stack) (Q : Ensures) :=
  ∀ tag (a : j.data tag) out, out.blocks.size = m.blocks.size + j.cost tag a →
    j.valid tag a out →
    Rule γ p (resume j.code j.stack j.exit out) out (j.own tag a) k vs
      (fun e final w => Q e final (j.events tag a ++ w))

theorem Edge.inject (edge : Edge j b γ p s m P) :
    Rule γ p s m P j.code j.stack (j.packet m) := by
  refine Rule.consequence edge (by iintro H;iexact H) ?_
  intro e out w
  unfold Site.packet
  iintro H
  iexists b
  iexact H

/-- Apply the tail once after forming the disjunction. Both proof rules
    quantify over all histories, continuations and external resources. -/
theorem bind (incoming : Rule γ p s m P j.code j.stack (j.packet m))
    (tail : Tail j γ p m k vs Q) : Rule γ p s m P k vs Q := by
  intro hist Φ F next
  apply incoming hist Φ F
  intro e mid w
  unfold Site.packet Site.arm
  iintro ⟨W,⟨%tag,%a,%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,charge,live⟩ := facts
  iapply tail tag a mid charge live _ Φ F (fun result final extra => by
    rw [List.append_assoc]
    exact next result final _) $$ [$W $A $F]

/-- A symbolic case split does not add a machine step. Each side still
    proves an edge from the full source configuration. -/
theorem split (test : Prop)
    (yes : test → Edge j true γ p s m P) (no : ¬test → Edge j false γ p s m P)
    (tail : Tail j γ p m k vs Q) : Rule γ p s m P k vs Q := by
  apply bind _ tail
  by_cases h : test
  · exact (yes h).inject
  · exact (no h).inject

/-- Require all successors of the actual silent choice. In particular
    narrowing a two-order evaluation to one order is insufficient. -/
theorem fork (orders : CoreLife.outgoing p (.live ks stack m) = [l,r])
    (left : RollbackTrace.observe (.live ks stack m) l = [])
    (right : RollbackTrace.observe (.live ks stack m) r = [])
    (first : Edge j false γ p l m P) (second : Edge j true γ p r m P)
    (tail : Tail j γ p m k vs Q) : Rule γ p (.live ks stack m) m P k vs Q := by
  apply bind _ tail
  intro hist Φ F resume
  apply wp_next
  intro t step
  have mem := CoreLife.mem_outgoing.mpr step
  rw [orders] at mem
  rcases List.mem_cons.mp mem with rfl|mem
  · rw [left,List.append_nil]
    exact first.inject hist Φ F resume
  · obtain rfl := List.mem_singleton.mp mem
    rw [right,List.append_nil]
    exact second.inject hist Φ F resume

end Theseus.Framework.Join
