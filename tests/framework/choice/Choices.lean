import Theseus.Framework.ChoiceMode
import ReceiptProfiles
import ReuseCount
import ReuseReset

namespace Choices
open Theseus.Framework.Revalidate ChoiceTrace

def count := cpp_choices% Count.Replay.policy Count.Replay.plan
def reset := cpp_choices% OwnerReset.Replay.cfg OwnerReset.Replay.plan

theorem countIndex : count = [1,2] := rfl
theorem resetIndex : reset = [1] := rfl

theorem countTape (a : Count.Replay.Args) :
    Plan.Loaded (Count.Replay.prior a) count := ⟨rfl⟩
theorem resetTape (a : OwnerReset.Replay.Args) :
    Plan.Loaded (OwnerReset.Replay.prior a) reset := ⟨rfl⟩

theorem countAttempts : (collect Count.Replay.policy Count.Replay.plan).candidates.length = 6 :=
  ChoiceTrace.count Count.Replay.policy Count.Replay.plan

theorem resetAttempts :
    (collect OwnerReset.Replay.cfg OwnerReset.Replay.plan).candidates.length = 2 :=
  ChoiceTrace.count OwnerReset.Replay.cfg OwnerReset.Replay.plan

open OwnerReset.Replay

def rival : Candidate := {rule with law := `alternative}
def tie : Policy := ⟨[rule,rival,rule],[],3⟩
def lowerCost : Policy := ⟨[rule,{rival with cost := 0}],[],2⟩
def priority : Policy := ⟨[rule,{rival with priority := 21,cost := 2}],[],2⟩
def off : Policy := {tie with disabled := [rule.law]}
def short : Policy := {tie with fuel := 2}
def absent : Policy := {tie with disabled := [rule.law,rival.law]}

theorem first : (run tie cleanup).index = 0 ∧ (run tie cleanup).answer = some rule := ⟨rfl,rfl⟩
theorem cheaper : (run lowerCost cleanup).index = 1 := rfl
theorem ranked : (run priority cleanup).index = 1 := rfl
theorem disabled : (run off cleanup).index = 1 := rfl
theorem refused : (run short cleanup).visited = [] ∧ (run short cleanup).answer = none :=
  ⟨rfl,rfl⟩
theorem allRejected : (run absent cleanup).visited.length = 3 ∧
    (run absent cleanup).answer = none := ⟨rfl,rfl⟩

/--
info: {"attempts":[],"ordinals":[],"schema":"theseus.choices/1"}
---
error: incomplete policy resolution
-/
#guard_msgs in
def noBudget := cpp_choices% short plan

/--
info: {"attempts":["OwnerReset.Nested.enter","alternative","OwnerReset.Nested.enter"],"ordinals":[],"schema":"theseus.choices/1"}
---
error: incomplete policy resolution
-/
#guard_msgs in
def noRule := cpp_choices% absent plan

/-- error: expected a closed policy or plan -/
#guard_msgs in
def openRule (p : Policy) := cpp_choices% p plan

#print axioms countTape
#print axioms resetTape
#print axioms countAttempts
#print axioms resetAttempts
#print axioms first
#print axioms cheaper
#print axioms ranked
#print axioms disabled
#print axioms refused
#print axioms allRejected

end Choices
