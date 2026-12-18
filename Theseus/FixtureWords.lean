import Theseus.FixturePrograms
import Theseus.FixtureCheck

/-! Expected application words. Coordinates are constants only here, in
closed theorems about these four translations. -/

namespace Theseus.Fixture
open RollbackTrace (Ticket)

structure Tree where
  root : Addr
  branch : Addr
  marker : Addr
  gate : Addr

def x : Tree := ⟨⟨3, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩⟩
def y : Tree := ⟨⟨19, 0⟩, ⟨20, 0⟩, ⟨24, 0⟩, ⟨25, 0⟩⟩
def tag : Addr := ⟨13, 0⟩

def Tree.rootTicket (t : Tree) (g : Nat) : Ticket := ⟨t.root, g, "_ZN4RootD1Ev"⟩
def Tree.branchTicket (t : Tree) (g : Nat) : Ticket := ⟨t.branch, g, "_ZN6BranchD1Ev"⟩
def Tree.markerTicket (t : Tree) (g : Nat) : Ticket := ⟨t.marker, g, "_ZN6MarkerD1Ev"⟩
def Tree.gateTicket (t : Tree) (g : Nat) : Ticket := ⟨t.gate, g, "_ZN4GateD1Ev"⟩

def adopt (t : Ticket) : List Fact := [.life (.registered t true), .life (.adopted t)]

def install (t : Tree) (g : Nat) (digit : Int) : List Fact :=
  adopt (t.markerTicket g) ++ [.installed t.marker g digit]

def members (t : Tree) (g : Nat) (digit : Int) : List Fact :=
  install t g digit ++ adopt (t.gateTicket g) ++ adopt (t.branchTicket g)

def fresh (t : Tree) (digit : Int) : List Fact :=
  members t 0 digit ++ [.life (.registered (t.rootTicket 0) false)]

def retire (t : Tree) (g : Nat) : List Fact :=
  [.life (.retired t.marker g), .life (.retired t.branch g), .life (.retired t.root g)]

def destruct (t : Tree) (g : Nat) (digit : Int) : List Fact :=
  [.life (.automatic (t.branchTicket g)), .life (.automatic (t.gateTicket g)),
   .life (.retired t.gate g), .life (.automatic (t.markerTicket g)), .marker t.marker digit]
   ++ retire t g

def automatic (t : Tree) (g : Nat) (digit : Int) : List Fact :=
  [.life (.automatic (t.rootTicket g))] ++ destruct t g digit

def launch (g : Nat) (left : Bool) (a b : Int) : List Fact :=
  [.life (.reserved x.root g), .life (.started x.root g), .arguments left a b]

def before : List Fact :=
  fresh x 1 ++ fresh y 2 ++ [.address tag, .life (.explicit x.root 0)] ++ destruct x 0 1

def success (g : Nat) (digit : Int) (checkPointer : Bool) : List Fact :=
  members x g digit ++ [.life (.published x.root g)] ++
    (if checkPointer then [.read tag g digit] else []) ++
    automatic y 0 2 ++ automatic x g digit

def straight (checkPointer : Bool := true) : List Fact :=
  before ++ launch 1 true 3 4 ++ success 1 3 checkPointer

/-- The interrupted word ends just after the tag-4 destructor dispatch. -/
def rollback : List Fact :=
  before ++ launch 1 false 4 3 ++ install x 1 4 ++
    [.raised 7, .life (.retired x.gate 1), .life (.automatic (x.markerTicket 1)),
     .marker x.marker 4]

def repaired : List Fact := rollback ++ retire x 1 ++ launch 2 true 5 0 ++ success 2 5 true
def reason := "exception escaped cleanup during unwinding"
def interrupted : List Fact := rollback ++ [.escaping 8 reason]
def unrepaired : List Fact := rollback ++ retire x 1 ++ automatic y 0 2

def termination : Outcome := .terminated reason
def diagnostic : Outcome :=
  .fault (.ub "tests/fixtures/lifetime/gap.cpp:38:11: destruction outside its lifetime")

def retrySet : List Result := [(straight true, .normal 123), (repaired, .normal 1425)]
def orderedSet : List Result := [(straight true, .normal 123)]
def escapeSet : List Result := [(straight true, .normal 123), (interrupted, termination)]
def gapSet : List Result := [(straight false, .normal 123), (unrepaired, diagnostic)]

end Theseus.Fixture
