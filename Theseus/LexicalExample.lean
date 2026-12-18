import Theseus.LexicalCleanup
import Theseus.Checkpoint

/-! Two reachable owner scopes. One complete replacement is destroyed
on normal scope exit. In the second program a comma operand throws before
the replacement constructor starts, and the enclosing handler cannot bypass
the implicit destructor check. The latter is a model-only UB regression. -/

namespace Theseus.Lexical.Witness
open Memory

def objKey : ClassKey := ⟨⟨1, 0⟩, "x", "X", "~X"⟩
def recX : Record := {name := "X", fields := [], dtor := some "~X"}
def info : Info := ⟨.record "X", .prvalue, "placement"⟩
def ptr : Info := {info with ty := .ptr info.ty}
def num : Info := {info with ty := .int}
def arg : Expr := .binary num "," (.raise {info with ty := .void} (some (.lit num 1))) (.lit num 0)
def init (fail : Bool) := Expr.construct info (if fail then "X(int)" else "")
  (if fail then [arg] else [])
def program (fail : Bool) : Program :=
  let body := Stmt.block [
    .decl ⟨"x", info.ty, false⟩ (.construct info "" []),
    .eval (.placeClass ptr "x" "X" (init fail))]
  { records := [recX], funcs := [
    ⟨"main", [], .int, .block [.attempt body [(none, .block [])]], false⟩,
    ⟨"~X", [⟨"this", ptr.ty, false⟩], .void, .block [], true⟩,
    ⟨"X(int)", [⟨"this", ptr.ty, false⟩, ⟨"n", .int, false⟩], .void, .block [], false⟩] }

def point (fail : Bool) (n : Nat) : Point :=
  match atStep (program fail) n with
  | .live code vs m => ⟨code, vs, m⟩
  | .final _ => ⟨[], [], default⟩

def root (fail : Bool) (n : Nat) : Block :=
  ((point fail n).mem.blocks[objKey.addr.block]?.join).getD default

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem before (fail : Bool) :
    Reaches (program fail) mode (initial (program fail)) (point fail 9).state ∧
    Owner (program fail) objKey (point fail 9).mem (root fail 9) := by
  refine ⟨?_, ⟨⟨recX, classOwner_iff.mpr ?_⟩, ?_, ?_, rfl⟩⟩
  · cases fail <;> exact atStep_reachable _ 9
  all_goals cases fail <;> rfl

abbrev Path (mode : Policy) (fail : Bool) (n : Nat) (es : List Event) :=
  History (program fail) mode objKey (point fail 9) es (point fail n)

private theorem reserve (fail : Bool) : Path mode fail 10 [.update .reserve] := by
  cases fail <;>
    exact History.event (es := []) .nil
      (.reserve (i := ptr) (alias := "x") rfl
        (.flat (classSlot_iff.mpr rfl) (classTransition_iff.mpr rfl)))

private theorem quiet {n : Nat} {fail : Bool} {es : List Event} (hist : Path mode fail n es)
    (label : String)
    (stepEq : step (program fail) (point fail n).state = some (label, (point fail (n + 1)).state))
    (frame : Away objKey.addr.block (point fail n).mem (point fail (n + 1)).mem) :
    Path mode fail (n + 1) es :=
  hist.other (step_sound stepEq) frame

theorem success : Path mode false 15
    [.update .reserve, .update (.start false), .update .publish] ∧
    Step (program false) mode (point false 15).state (point false 16).state := by
  have h := quiet (mode := mode) (reserve false) "construct" rfl .idle
  have start : Path mode false 12 [.update .reserve, .update (.start false)] :=
    h.event (.start (i := info) (f := "") (order := []) rfl
      (.flat (classSlot_iff.mpr rfl) (classTransition_iff.mpr rfl)) rfl .idle)
  have publish : Path mode false 13 [.update .reserve, .update (.start false), .update .publish] :=
    start.event (.commit (i := ptr) (.flat (classSlot_iff.mpr rfl)
      (classTransition_iff.mpr rfl)))
  exact ⟨quiet (quiet publish "drop" rfl .idle) "leave" rfl .idle,
    step_sound (label := "destroy") rfl⟩

/-- The automatic call enters the destructor of generation 1. -/
theorem replacement_target (mode : Policy) :
    ∃ during b, (point false 15).mem.beginDestruction (.loc objKey.addr) = .ok during ∧
      during.blocks[objKey.addr.block]? = some (some b) ∧
      b.phase = .destroying ∧ b.generation = 1 := by
  obtain ⟨path, step⟩ := success (mode := mode)
  obtain ⟨_, now, during, _, _, _, _, _, _, _, stamp, _, begin, target, _⟩ :=
    path.implicit_target (before false (mode := mode)).2
      (k := (point false 15).code.tail) rfl step
  exact ⟨during, _, begin, target, rfl, stamp⟩

theorem failed : Path mode true 19 [.update .reserve, .update (.retire "placement")] := by
  have h := quiet (mode := mode) (reserve true) "construct" rfl .idle
  have binary := quiet h "binary" rfl .idle
  have raise := quiet binary "raise" rfl .idle
  have lit := quiet raise "lit" rfl .idle
  have thrown := quiet lit "throwValue" rfl
    (.append (fresh := #[some (((point true 15).mem.blocks[2]?.join).getD default)]))
  have unwound := quiet thrown "unwindCleanup" rfl .idle
  have retired : Path mode true 17 [.update .reserve, .update (.retire "placement")] :=
    unwound.event (.retire (i := ptr) (classSlot_iff.mpr rfl) (classTransition_iff.mpr rfl))
  exact quiet (quiet retired "unwindCleanup" rfl .idle) "leave" rfl .idle

theorem failed_ub (mode : Policy) :
    Reaches (program true) mode (initial (program true))
      (.final (.fault (.ub "placement: destruction outside its lifetime"))) := by
  obtain ⟨reached, owner⟩ := before true (mode := mode)
  exact reached.trans ((failed (mode := mode)).gap (es := [.update .reserve])
    (loc := "placement") owner (k := (point true 19).code.tail) rfl).1

end Theseus.Lexical.Witness
