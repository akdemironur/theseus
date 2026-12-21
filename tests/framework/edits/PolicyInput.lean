import ReuseCount

namespace Count.Replay.PolicyOnly
open Theseus Theseus.Framework Theseus.Framework.Revalidate

def now (a : Args) (cfg : Revalidate.Policy) := {world a Pair.editA with policy := cfg}

def Exact (a : Args) : Prop :=
  ∀ cfg, Plan.Matches (now a cfg) (prior a) ↔ cfg = policy

def raiseAt (i : Nat) : Revalidate.Policy :=
  {policy with rules := policy.rules.modify i fun x => {x with priority := x.priority + 1}}

def stable (cfg : Revalidate.Policy) : Prop :=
  cfg.fuel = policy.fuel ∧ cfg.disabled = policy.disabled ∧
    cfg.rules.map (fun r => (r.law,r.task,r.cost)) = policy.rules.map (fun r => (r.law,r.task,r.cost))

def Controls (a : Args) : Prop :=
  Plan.Matches (world a Pair.editA) (prior a) ∧
  ¬ Plan.Matches (now a (raiseAt 0)) (prior a) ∧
  ¬ Plan.Matches (now a (raiseAt 1)) (prior a)

theorem exercise {a : Args} (valid : Exact a) : Controls a :=
  ⟨(valid policy).2 rfl,fun h => (by decide : raiseAt 0 ≠ policy) ((valid _).1 h),
    fun h => (by decide : raiseAt 1 ≠ policy) ((valid _).1 h)⟩

#print axioms exercise
end Count.Replay.PolicyOnly
