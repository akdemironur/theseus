import Theseus.Interface.Catalog

open Theseus Theseus.Interface

namespace Joint
def k : Key := (0,[1])
def j : Key := (1,[1])
def program : Program := {funcs := []}
def tests (x : Int) : Test := ⟨.live [.push (.num x)] [] {}, x⟩
def rows : List Int := [0,1]

-- Either side in isolation closes. The shared decision cannot be both.
def shared : Library Int := fun _ => .ask k (.emit 0) (.emit 1)
example : (requirements tests shared [0]).search.isSome = true := by decide +kernel
example : (requirements tests shared [1]).search.isSome = true := by decide +kernel
example : ¬ Derivable program rows tests shared :=
  conflict [0,1] (by decide +kernel)

-- Inactive branches impose no conditions. The second cut reuses the
-- first key, with a compatible answer on only one branch.
def chain : Library Int := fun x =>
  (Plan.ask k (.emit 1) (.emit 2)).bind fun a =>
    if a = 1 then .ask k (.ask j (.emit x) .closed) .closed
    else .ask k (.emit x) .closed

theorem machine : Claim program (rows.map tests) :=
  verified (arity := 1) (fuel := 2) (by decide +kernel)

example : Derivable program rows tests chain :=
  (normalize ..).mpr ⟨machine,by decide +kernel⟩
example : (requirements tests chain rows).eval (Condition.read [(k,false),(j,true)]) = false :=
  by decide +kernel

def alternatives : Catalog Int where
  dimensions := 2
  cost m := (if 0 ∈ m then 3 else 0) + (if 1 ∈ m then 1 else 0)
  library m x :=
    if 0 ∈ m then .emit x
    else if 1 ∈ m then menu [x] 0 [.emit 0,.emit 1] else shared x

example : alternatives.best rows tests = some [1] := by decide +kernel
example : alternatives.Minimum program rows tests [1] :=
  Catalog.minimum (by decide +kernel) ((normalize ..).mpr ⟨machine,by decide +kernel⟩)
    (by decide +kernel)
example : alternatives.lowerBound rows tests 3 = false := by decide +kernel

-- No single rule is blocked by all rows. Every two admit a common choice.
def overlapping : Library Int := fun x =>
  menu [] 0 ([0,1,2].map fun y => if x = y then .closed else .emit x)
example : conflictRows [0,1,2] tests overlapping = [0,1,2] := by decide +kernel
example : ¬ Derivable program [0,1,2] tests overlapping :=
  conflict [0,1,2] (by decide +kernel)

#print axioms Condition.exactSearch
#print axioms Theseus.Interface.normalize
#print axioms Catalog.minimum
#print axioms conflict
#print axioms replay
end Joint
