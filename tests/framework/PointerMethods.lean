import Theseus.Framework.PublishMode
import Theseus.Framework.NestedMode
import Theseus.Framework.Discharge
import PointerHeader

/-! Non-owning cursors can alias. Following one copies its pointer without
touching the source, transferring permissions or freeing either pointee.
Samples, separately, owns a scalar array of arbitrary length. -/
namespace checks
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed

def current := (cpp_select% (field pointerheader_declarations "Cursor" "current")).field.id
def peek := (cpp_select% (select pointerheader_declarations (.method "Cursor" "peek"))).key
def go := (cpp_select% (select pointerheader_declarations (.method "Cursor" "go"))).key
def follow := (cpp_select% (select pointerheader_declarations (.method "Cursor" "follow"))).key
def createCursor := (cpp_select% (select pointerheader_declarations (.constructor "Cursor"))).key
def endCursor := (cpp_select% (select pointerheader_declarations (.destructor "Cursor"))).key

abbrev Position (m : Memory) (s : Library.OneField.Site) (a : Addr) :=
  MemberSlot m s.loc s.field "Cursor" current (s.header .live)
    (Library.OneField.member s.root 0 (.ptr .int) (.ptr a)) 0 (.ptr .int) (.ptr a)

variable {p : Program} {m : Memory} {s r : Library.OneField.Site} {a b : Addr}

theorem readCursor (link : Header.Linked pointerheader p) (h : Position m s a) :
    FramedEffect p peek s.loc [] m m (.ptr a) 1 := by
  refine ⟨rfl,?_⟩
  intro f
  have slot := h.transport (fun _ lt _ => f.prior _ _ lt) (f.runtime _ h.cell.runtime)
  cpp_fields link [slot]

def setCursor (m : Memory) (s : Library.OneField.Site) (a b : Addr) :=
  put m s.field (Library.OneField.member s.root 0 (.ptr .int) (.ptr a)) (.ptr b)

theorem goCursor (link : Header.Linked pointerheader p) (h : Position m s a) (b : Addr) :
    FramedEffect p go s.loc [.ptr b] m (setCursor m s a b) .unit 2 := by
  refine ⟨by simp [setCursor,put],?_⟩
  intro f
  have slot := h.transport (fun _ lt _ => f.prior _ _ lt) (f.runtime _ h.cell.runtime)
  unfold setCursor
  rw [← f.write h.cell]
  cpp_fields link [slot]

theorem followCursor (link : Header.Linked pointerheader p) (left : Position m s a) (right : Position m r b)
    (different : s.root ≠ r.root) (apart : s.member ≠ s.root) :
    OrdinaryEffect p follow s.loc [.loc r.loc] m (setCursor m s a b) (.loc s.loc) 4 := by
  have get := readCursor link right
  have set := goCursor link left b
  have root : Library.Method.Direct (setCursor m s a b) s.loc (s.header .live) "Cursor" :=
    left.direct.transport (by simp [setCursor,put,Library.OneField.Site.loc,
      Library.OneField.Site.field,apart]) left.cell.runtime
  cpp_nested_enter link with left.direct right.direct
  cpp_nested_resume link

def cursorPlace (id : String) (root : Nat) (scope : Scope) (outside : List Scope) : Destination :=
  ⟨"Cursor",id,current,endCursor,.int,root,scope,outside⟩

theorem publishCursor {id : String} {root : Nat} {scope : Scope} {outside : List Scope}
    {i : Info} (link : Header.Linked pointerheader p) (h : (cursorPlace id root scope outside).Reserved m)
    (ty : i.ty = .record "Cursor") (room : m.blocks.size + 3 ≤ 2^31) (k : Code) (vs : Stack) :
    let d := cursorPlace id root scope outside
    To p (.live (.construct i createCursor [0] :: .initLocal i d.binding d.loc :: k) (.ptr a :: vs) m)
      (.live k vs (d.published m (.ptr a) 2)) := by
  intro d
  cpp_publish link h using (Library.Method.Arg.pointer _ a) spending 0

def samples (id : String) (root member : Nat) : Library.OneField.Site :=
  ⟨"Samples",id,(cpp_select% (field pointerheader_declarations "Samples" "data")).field.id,root,member⟩
def destructor := cpp_select% (select pointerheader_declarations (.destructor "Samples"))

theorem dropSamples {id : String} {root member n : Nat} {q : Option Nat}
    (link : Header.Linked pointerheader p)
    (live : ScalarMember.Live m (samples id root member) (.ptr .int) (.ptr (baseAddress q)))
    (target : Disposable m true .int n q) (room : m.blocks.size + 1 ≤ 2^31) :
    let t := samples id root member
    Dispose p destructor.key (.loc t.loc) m (ScalarMember.result m t (.ptr .int) (.ptr (baseAddress q)) q)
      [.entered ⟨t.loc,0,destructor.key⟩] := by
  intro t
  apply ScalarMember.finalizer (destructor.link link) live target rfl rfl rfl room
  have cell := live.enter
  have active := live.retained target
  repeat' cpp_field_step

/--
error: unsolved goals
case exec.result.«tests/framework/cursor.hpp:4:33»
p : Program
m : Memory
s r : Library.OneField.Site
a b : Addr
link : Header.Linked pointerheader p
h : Position m s a
i✝ : Info
order✝ : List Nat
stack✝ : Stack
k✝ : Code
vs✝ : Stack
gathered✝ : gather order✝ stack✝ = ([Value.ptr s.loc], vs✝)
phase✝ : dispatchPhase m (Value.loc s.loc) k✝ = Value.loc s.loc
room✝ : m.blocks.size + 1 ≤ 2 ^ 31
source✝ : Position m s a
rt✝ : m.constantFloor = none
⊢ Value.ptr a = Value.ptr b
-/
#guard_msgs in
example (link : Header.Linked pointerheader p) (h : Position m s a) :
    FieldEffect p peek s.loc [] m m (.ptr b) 1 := by
  cpp_fields link [h]

end checks
