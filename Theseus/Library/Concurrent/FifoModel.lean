import Theseus.Library.Concurrent.Contract
import Theseus.Library.Concurrent.Setup
import Theseus.Library.Concurrent.History

/-! Two result channels. The wrapper returns a Boolean. The worker's
separate referenced integer is read at release, even on failure. -/
namespace Theseus.Library.Concurrent.FIFO
open Queue

inductive Op where
  | push (x : Int)
  | pop
  deriving DecidableEq, Repr

abbrev Answer := History.Answer

def request (op : Op) (old : Int) : History.Op :=
  match op with
  | .push x => .push x
  | .pop => .pop old

def valid : Op → Prop
  | .push x => Logic.Fits x
  | .pop => True

def output (old : Int) : Answer → Int
  | .popped _ y => y
  | _ => old

def model (n : Nat) : Model Op Answer (List Int) where
  start := []
  apply _ op old xs :=
    let (a,ys) := Fifo.step n xs (request op old)
    ((a,output old a),ys)
  eligible := valid
  cost := 2
  finalCost := 1

def info (cfg : Setup.Config) (op : Op) : Info :=
  ⟨.bool,.prvalue,cfg.d.loc (match op with | .push _ => 13 | .pop => 18) 10⟩

def enter (cfg : Setup.Config) (t : Bool) (op : Op) (m : Memory) : State :=
  let (name,arg) := match op with
    | .push x => (pushName,Value.num x)
    | .pop => (popName,Value.loc (cfg.out t))
  .live [.invoke (info cfg op) name [0,1]] [arg,.ptr cfg.site.loc] m

def observe (cfg : Setup.Config) (t : Bool) (op : Op) (v : Value) (m : Memory) :
    Option (Answer × Int) := do
  let .ok (.num z) := m.load (.loc (cfg.out t)) | none
  let .num b := v | none
  guard (b = 0 ∨ b = 1)
  match op with
  | .push _ => some (.pushed (b == 1),z)
  | .pop => some (.popped (b == 1) z,z)

def interface (cfg : Setup.Config) : Interface Op Answer := ⟨enter cfg,observe cfg⟩

def parallelOps : Bool → List Op
  | false => [.push 10,.pop]
  | true => [.pop,.push 20]

end Theseus.Library.Concurrent.FIFO
