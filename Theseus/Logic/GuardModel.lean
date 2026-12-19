import Theseus.Logic.Programs
import Theseus.Logic.Contracts

/-! The live caller, register obligation and saved integer of Restore.
The two other caller blocks are arbitrary. They never become part of
the guard's footprint. No caller binding has to name the referent. -/

namespace Theseus.Logic.Guard
open RollbackTrace

def addr (i : Nat) : Addr := ⟨i, 0⟩
def x := addr 1
def obj := addr 6
def saved := addr 7
def dtor := "_ZN7RestoreD1Ev"
def fn := "_Z7attemptRiii"
def event := Event.entered ⟨obj, 0, dtor⟩
def ex : ExceptionObject := ⟨.int,.loc (addr 10)⟩

structure Caller where
  id : String
  generation : Nat
  left : Option Block
  right : Option Block
  inner : Scope
  outer : Scope
  root : Scope

def Caller.scopes (c : Caller) : List Scope :=
  [{c.inner with constantStart := none}, {c.outer with constantStart := none},
    {c.root with constantStart := none}]

def integer (n : Int) (localDecl : Option String := none) (g : Nat := 0) : Block :=
  { storage := .auto, size := 1, ty := some .int, fill := .uninit,
    cells := Std.TreeMap.ofList [(0, Value.num n)], localDecl, generation := g }

def Caller.cell (c : Caller) (n : Int) := integer n c.id c.generation

def Caller.mem (c : Caller) (n : Int) : Memory :=
  ⟨#[none, some (c.cell n), c.left, c.right], c.scopes⟩

def params : Scope :=
  {names := [("d6",addr 5), ("d5",addr 4), ("d4",x)], owned := [5,4]}

def guardScope : Scope :=
  {names := [("d7",obj)], owned := [obj.block], exits := [(dtor,.loc obj)]}

def localScope : Scope :=
  {guardScope with names := ("d8",addr 9) :: guardScope.names, owned := [9,6]}

/-- The layout of one automatic Restore. The owner and its by-value
member have separate lifetime identities. The reference is a borrow. -/
structure Layout where
  id : String
  root : Nat
  generation : Nat
  ref : Addr
  copy : Nat
  copyGeneration : Nat

def Layout.header (l : Layout) : Block :=
  { storage := .auto, size := 1, localDecl := some l.id, ty := some (.record "Restore"),
    fields := [⟨"d2",true,some l.ref,0⟩,⟨"d3",false,some (addr l.copy),8⟩],
    generation := l.generation, recordBytes := 16,
    fill := .uninit, cells := ∅ }

def Layout.member (l : Layout) (n : Int) : Block :=
  {integer n with storage := .member, position := some (l.root,8), generation := l.copyGeneration}

def localLayout : Layout := ⟨"d7",obj.block,0,x,saved.block,0⟩
def guardBlock := localLayout.header
def savedBlock := localLayout.member

def exceptionBlock (n : Int) : Block := {integer n with storage := .exception}

/-- One pending action on the active scope. The formula says nothing
about the value of the external cell, which may change independently. -/
structure ObligationAt (l : Layout) (m : Memory) (n : Int) : Prop where
  live : m.blocks[l.root]? = some (some l.header)
  stored : HasInt m (addr l.copy) (l.member n) n
  valid : l.root ≠ 0
  external : l.root ≠ l.ref.block
  separate : l.copy ≠ l.ref.block
  exit : ∃ s ss, m.scopes = s :: ss ∧ s.exits = [(dtor,.loc (addr l.root))] ∧ l.root ∈ s.owned

theorem ObligationAt.fields {l : Layout} {m : Memory} {n : Int}
    (h : ObligationAt l m n) :
    m.member (.loc (addr l.root)) "d2" = .ok (.loc l.ref) ∧
    m.member (.loc (addr l.root)) "d3" = .ok (.loc (addr l.copy)) := by
  have elem : m.element (addr l.root) = .ok l.header := by
    simp [Memory.element, Memory.storageAt, addr, h.valid, h.live, Layout.header]
  simp only [Memory.member, Memory.recordAt, elem, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  exact ⟨rfl,rfl⟩

abbrev Obligation := ObligationAt localLayout

def constructed (c : Caller) (n a b : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b),
    some guardBlock,some (savedBlock n),none], guardScope :: params :: c.scopes⟩

def localMem (c : Caller) (n a b v : Int) (slot : Block) : Memory :=
  ⟨#[none,some (c.cell v),c.left,c.right,some (integer a),some (integer b),
    some guardBlock,some (savedBlock n),none,some slot], localScope :: params :: c.scopes⟩

def reserved : Block :=
  { storage := .auto, size := 1, ty := some .int, phase := .reserved,
    localDecl := some "d8", fill := .uninit, cells := ∅ }

def owed (c : Caller) (n a b v : Int) (unwind : Bool) : Memory :=
  ⟨if unwind then
    #[none,some (c.cell v),c.left,c.right,some (integer a),some (integer b),
      some guardBlock,some (savedBlock n),none,none,some (exceptionBlock v)]
    else
    #[none,some (c.cell v),c.left,c.right,some (integer a),some (integer b),
      some guardBlock,some (savedBlock n),none,none],
    localScope :: params :: c.scopes⟩

def destroyed (c : Caller) (n a b v : Int) (unwind : Bool) : Memory :=
  ⟨if unwind then
    #[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b),
      none,none,none,none,some (exceptionBlock v),none]
    else
    #[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b),
      none,none,none,none,none],
    localScope :: params :: c.scopes⟩

def normal (c : Caller) (n : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,none,none,none,none,none,none,none],c.scopes⟩

def thrown (c : Caller) (n : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,none,none,none,none,none,none,
    some (exceptionBlock (n+1)),none],c.scopes⟩

theorem ctor_owns (c : Caller) (n a b : Int) :
    Obligation (constructed c n a b) n := by
  exact ⟨rfl,⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide,
    guardScope,params :: c.scopes,rfl,rfl,.head _⟩

theorem borrower_preserves (c : Caller) (n a b v : Int) (slot : Block) :
    Obligation (localMem c n a b v slot) n := by
  exact ⟨rfl,⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide,
    localScope,params :: c.scopes,rfl,rfl,.tail _ (.head _)⟩

theorem dtor_ready (c : Caller) (n a b v : Int) (unwind : Bool) :
    Obligation (owed c n a b v unwind) n ∧
    (owed c n a b v unwind).load (.loc x) = .ok (.num v) := by
  cases unwind <;>
    exact ⟨⟨rfl,⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide,
      localScope,params :: c.scopes,rfl,rfl,.tail _ (.head _)⟩,rfl⟩

theorem restored (c : Caller) (n a b v : Int) (unwind : Bool) :
    (destroyed c n a b v unwind).load (.loc x) = .ok (.num n) ∧
    (destroyed c n a b v unwind).blocks[obj.block]? = some none ∧
    (destroyed c n a b v unwind).blocks[saved.block]? = some none := by
  cases unwind <;> exact ⟨rfl,rfl,rfl⟩

/-- A call returns a live control and operand stack. An exceptional
exit preserves the suspended stack until the handler chooses its own. -/
def resume (c : Caller) (n a b : Int) (k : Code) (vs : Stack) : State :=
  if a < b then .live (.propagate ex :: k) vs (thrown c n)
  else .live k (.num (n+1) :: vs) (normal c n)

def Attempt : Prop :=
  ∀ (i : Info) (order : List Nat) (args : Stack) (k : Code) (vs : Stack)
    (c : Caller) (n a b : Int),
    gather order args = ([.loc x,.num a,.num b], vs) →
    escapesCleanup ex k = false → Fits n → n < 2147483647 → Fits a → Fits b →
    Segment restore (.live (.invoke i fn order :: k) args (c.mem n))
      (resume c n a b k vs) [event]

end Theseus.Logic.Guard
