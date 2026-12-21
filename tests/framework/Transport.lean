import Theseus.Framework.TransportMemory

namespace TransportTest
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport
open Iris Iris.BI
local bi (IProp CppGF)

/- A receiver in block 1 shares the spelling of a field with an unrelated
   record in block 3. Retain its location and the entire external frame. -/
def loc : Addr := ⟨1,0⟩
def field : Addr := ⟨2,0⟩
def info : Info := ⟨.int,.lvalue,"sample:1:1"⟩
def freeInfo : Info := ⟨.void,.prvalue,"sample:2:1"⟩
def rename (n : String) := "x" ++ n

def shift : Action where
  owner := "Cell"
  field := rename
  injective := by intro x y h; simpa [rename] using h
  instruction
    | .field i n => .field i (rename n)
    | other => other

def header (name : String) (f : Addr) : Block :=
  { storage := .auto, size := 1, ty := some (.record name), fill := .uninit,
    fields := [⟨"f",false,some f,0⟩], cells := ∅, generation := 7 }

def data (j : Nat) (x : Int) : Block :=
  { storage := .member, size := 1, ty := some .int, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num x), position := some (j,0) }

def before (x y : Int) : Memory :=
  { blocks := #[none,some (header "Cell" field),some (data 1 x),
                 some (header "Other" ⟨4,0⟩),some (data 3 y)] }

theorem sameName (x y : Int) :
    (shift.memory (before x y)).member (.loc loc) "xf" = .ok (.loc field) ∧
    (shift.memory (before x y)).member (.loc ⟨3,0⟩) "f" = .ok (.loc ⟨4,0⟩) := by
  simp [Action.memory,before]
  constructor <;> rfl

def src : Program := ⟨[],[],[],none⟩
def dst : Program := {src with funcs := [⟨"external",[],.void,.skip,false⟩]}

def read (x y : Int) (vs : Stack) : State :=
  .live [.field info "f"] (.loc loc :: vs) (before x y)

inductive Region (x y : Int) (vs : Stack) : State → Prop where
  | start : Region x y vs (read x y vs)
  | done : Region x y vs (.live [] (.loc field :: vs) (before x y))

variable {x y : Int} {vs : Stack}

theorem closed : Closed src (Region x y vs) := by
  intro i code stack m ready t h
  cases ready
  have eq : t = .live [] (.loc field :: vs) (before x y) := List.mem_singleton.mp h
  exact eq.symm ▸ .done

theorem mapped (k : Code) : Embeds shift k src dst (Region x y vs) := by
  intro i code stack m ready
  cases ready
  refine ⟨?_,?_⟩
  · change [readField info "xf" k (.loc loc :: vs) (shift.memory (before x y))] =
      [.live k (.loc field :: vs) (shift.memory (before x y))]
    simp only [readField,pop,checked,Bind.bind,Except.bind,(sameName x y).1]
    rfl
  intro u h
  have eq : u = .live [] (.loc field :: vs) (before x y) := List.mem_singleton.mp h
  rw [eq]
  rfl

theorem fieldRule (γ : GName) (k : Code) (frame : Assertion) :
    Rule γ dst (.live (.field info "xf" :: k) (.loc loc :: vs) (shift.memory (before x y)))
      (shift.memory (before x y)) iprop(integer γ field 0 x ∗ frame) k vs
      (fun e out w => iprop(exactPost (shift.memory (before x y)) (.value (.loc field))
        (shift.memory (before x y)) [] (integer γ field 0 x) 0 e out w ∗ frame)) := by
  have source : Local γ src [.field info "f"] (.loc loc :: vs) (before x y)
      (integer γ field 0 x) vs (.value (.loc field)) (before x y) [] (integer γ field 0 x) 0 :=
    ⟨.value _,Segment.one rfl rfl,bupd_intro,rfl⟩
  exact (rule source Region.start closed (mapped k)).frame frame

/- A method pins the receiver. A free function with the same key and
   statement body admits a second order. Checking the fixed step would
   silently accept the change. -/
def named (id : String) : Program :=
  { src with funcs := [⟨"f",[⟨id,.ptr (.record "Cell"),false⟩,⟨"n",.int,false⟩],.void,.skip,true⟩] }

def call : State :=
  .live [.eval (.call info "f" [.var info "c",.lit info 1])] [] {}

theorem fixedAgrees :
    step (named "this") call = step (named "arg") (shift.state [] call) := by
  simp [call,Action.state,Action.memory]
  rfl

theorem rejectDroppedChoice :
    ¬ Edge shift [] (named "this") (named "arg") call := by
  intro h
  have count := congrArg List.length h.choices
  change 2 = 1 at count
  contradiction

/- Dispatch checks for a shifted record. Both the earlier unrelated
   declaration and the unchanged receiver generation are significant. -/
def record : Record :=
  {name := "Cell",fields := [⟨"f",.int,false⟩],dtor := some "drop"}
def fn (key : String) : Func :=
  ⟨key,[⟨"this",.ptr (.record "Cell"),false⟩],.void,.skip,true⟩
def original : Program :=
  {src with funcs := [fn "touch",fn "drop"],records := [record]}
def combined : Program :=
  {dst with
    funcs := dst.funcs ++ original.funcs
    records := [{name := "Other",fields := record.fields},shift.layout record]}
def selected (key : String) : Method :=
  ⟨Theseus.Framework.Binding.read original key,.void,.skip,.skip,record⟩

theorem touch : Realization shift original combined (selected "touch") :=
  ⟨⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem drop : Realization shift original combined (selected "drop") :=
  ⟨⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem direct (x y : Int) :
    Library.Method.Direct (before x y) loc (header "Cell" field) shift.owner :=
  ⟨by decide,rfl,by decide,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩

theorem invoke (k : Code) (vs : Stack) (ok : Object.Ordinary k) (x y : Int) :
    Edge shift k original combined (.live [.invoke info "touch" [0]] (.ptr loc :: vs) (before x y)) :=
  touch.invoke info vs rfl rfl ok (direct x y) rfl (by change 6 ≤ 2^31; decide)

theorem destroy (k : Code) (vs : Stack) (x y : Int) :
    Edge shift k original combined (.live [.destroy "drop" (.loc loc)] vs (before x y)) :=
  drop.destroy k vs rfl rfl rfl rfl rfl (direct x y) rfl rfl rfl (by change 6 ≤ 2^31; decide)

def changed : Program :=
  {combined with funcs := dst.funcs ++ [fn "touch",{fn "drop" with body := .ret none}]}

theorem staleBody : ¬ Realization shift original changed (selected "drop") := by
  intro stale
  have bad : some {fn "drop" with body := .ret none} = some (fn "drop") := stale.toLookup
  cases bad

theorem mappedRead (k code : Code) (vs : Stack) (x y : Int) :
    Edge shift k original combined
      (.live (.field info "f" :: code) (.loc loc :: vs) (before x y)) :=
  shift.memberEdge (f := ⟨"f",false,some field,0⟩) (dest := field)
    original combined k code vs (direct x y) rfl rfl rfl

theorem release (k code : Code) (vs : Stack) (x : Int) :
    let b := {data 1 x with storage := .dynamic false,position := none}
    let m := Memory.mk #[none,some b] [{}]
    Edge shift k original combined (.live (.free freeInfo false :: code) (.ptr loc :: vs) m) := by
  intro b m
  have ticket : Allocation m loc.block b (.dynamic false) .int 1 :=
    ⟨by decide,rfl,rfl,rfl,rfl⟩
  have plain : Library.Dynamic.Plain b := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact shift.deallocate original combined k code vs ticket plain rfl

theorem noChargeChange (x y : Int) :
    let m := before x y
    shift.memory (m.expire loc.block) = (shift.memory m).expire loc.block ∧
    (shift.memory (m.expire loc.block)).blocks.size = m.blocks.size ∧
    (shift.memory (m.expire loc.block)).blocks[1]? = some none ∧
    (shift.memory (m.expire loc.block)).blocks[2]? = some none ∧
    (shift.memory (m.expire loc.block)).blocks[3]? = some (some (header "Other" ⟨4,0⟩)) := by
  intro m
  refine ⟨shift.expire _ _,shift.size _,?_,?_,?_⟩
  · rw [Action.memory,Array.getElem?_map]
    rfl
  · rw [Action.memory,Array.getElem?_map]
    rfl
  have other : (m.expire loc.block).blocks[3]? = some (some (header "Other" ⟨4,0⟩)) := rfl
  exact Action.present (a := shift) other

#print axioms mappedRead
#print axioms release
#print axioms noChargeChange
#print axioms Action.retire
#print axioms Action.leave
#print axioms Action.actions
#print axioms Action.memberActions
#print axioms Action.endObject
#print axioms Action.destroyMembers
#print axioms Action.implicit
#print axioms Action.deleteNull
#print axioms Action.leaveEdge
#print axioms Action.expireEdge
#print axioms Action.loadEdge
#print axioms Action.derefEdge
#print axioms Action.storeEdge
#print axioms Action.write
#print axioms Action.padded
#print axioms invoke
#print axioms destroy
#print axioms staleBody
#print axioms sameName
#print axioms fieldRule
#print axioms fixedAgrees
#print axioms rejectDroppedChoice
#print axioms Theseus.Framework.Transport.Edge.steps
#print axioms Theseus.Framework.Transport.Edge.progress
#print axioms Theseus.Framework.Transport.segment
#print axioms Theseus.Framework.Transport.rule
#print axioms Theseus.Framework.Transport.method

end TransportTest
