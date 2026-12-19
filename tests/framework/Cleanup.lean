import Theseus.Framework.Cleanup
import Theseus.Framework.SelectionMode
import Theseus.FixturePrograms

open Theseus Theseus.Framework Theseus.Logic
namespace CleanupTests

def gate := cpp_select% (layout Fixture.ordered "Gate")
def closeGate := (cpp_select% (destructor gate)).val
def value := (cpp_select% (gate.member 0)).field.id

def addr (i : Nat) : Addr := ⟨i,0⟩

def header (i g : Nat) : Block :=
  {storage := .auto, size := 1, ty := some (.record gate.owner), fill := .uninit,
   fields := [⟨value,false,some (addr (i+1)),0⟩], recordBytes := 4, cells := ∅, generation := g}

def cell (i : Nat) (v : Int) : Block :=
  {storage := .member, size := 1, ty := some .int, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num v), position := some (i,0)}

def due (i : Nat) := (closeGate.key, Value.loc (addr i))
def seen (i g : Nat) := RollbackTrace.Event.entered ⟨addr i,g,closeGate.key⟩

def group : Scope := {owned := [3,1], exits := [due 3,due 1]}

def both (x y : Int) : Memory :=
  ⟨#[none,some (header 1 0),some (cell 1 x),some (header 3 2),some (cell 3 y)], [group]⟩
def older (x : Int) : Memory :=
  ⟨#[none,some (header 1 0),some (cell 1 x),none,none,none], [group]⟩
def cleared : Memory := ⟨#[none,none,none,none,none,none,none], [group]⟩

variable (x y : Int)

theorem remove (young : Bool) :
    let (i,g,before,after) := if young then (3,2,both x y,older x) else (1,0,older x,cleared)
    Dispose Fixture.ordered closeGate.key (.loc (addr i)) before after [seen i g] := by
  let i := if young then 3 else 1
  let g := if young then 2 else 0
  let before := if young then both x y else older x
  let after := if young then older x else cleared
  let m := destroying before (addr i) (header i g)
  have body : Exec Fixture.ordered closeGate.fn.body m m := by
    exact ExecList.braced (mid := m.enter) .nil rfl
  have step := Dispose.explicit (m := before) (a := addr i)
    (before := header i g)
    closeGate (by cases young <;> rfl) rfl rfl (by decide)
    (by cases young <;> intro k vs <;> rfl) body
    (by cases young <;> rfl)
    (.cons (Dispose.leaf (a := addr (i+1)) (m := m.leave)
      (by cases young <;> rfl) (by cases young <;> rfl) (by cases young <;> rfl)) .nil)
    (by cases young <;> rfl)
  have eq : (m.leave.finishDestruction (.loc (addr (i+1)))).finishDestruction (.loc (addr i)) =
      after := by cases young <;> rfl'
  rw [eq] at step
  cases young <;> exact step

theorem pair : Drain Fixture.ordered [due 3,due 1] (both x y) cleared [seen 3 2,seen 1 0] :=
  .cons (remove x y true) (.cons (remove x y false) .nil)

example (e : Exit) (k : Code) (vs : Stack) :
    Segment Fixture.ordered (resume (.leave :: .leave :: k) vs e (both x y).enter)
      (resume k vs e cleared.leave) [seen 3 2,seen 1 0] := by
  exact ((pair x y).single rfl).enter.run

example : ¬ Drain Fixture.ordered [due 3,due 1] (both x y) cleared [seen 1 0,seen 3 2] := by
  intro reversed
  obtain ⟨tail,bad⟩ := reversed.first
  change seen 1 0 :: _ = seen 3 2 :: _ at bad
  have first := (List.cons.inj bad).1
  exact (by decide : seen 1 0 ≠ seen 3 2) first

/-- The throwing Gate constructor has initialized its integer. Abort
releases that field but never invokes the owner's explicit destructor. -/
def payload : Block :=
  {storage := .exception, size := 1, ty := some .int, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 7)}

def interrupted : Memory :=
  ⟨#[none,some {header 1 0 with phase := .constructing},some (cell 1 3),some payload], [{}]⟩

def ex : ExceptionObject := ⟨.int,.loc (addr 3)⟩

example (k : Code) (vs : Stack) :
    To Fixture.ordered (.live (.propagate ex :: .register closeGate.key (.loc (addr 1)) :: k)
        vs interrupted)
      (.live (.propagate ex :: k) vs ⟨#[none,none,none,some payload],[{}]⟩) := by
  have steps := Drain.cons (Dispose.leaf (p := Fixture.ordered) (m := interrupted)
    (a := addr 2) rfl rfl rfl) .nil
  exact steps.abort rfl

end CleanupTests
