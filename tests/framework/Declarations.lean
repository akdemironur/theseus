import Theseus.Library.Execution
import Theseus.Logic.WP
import Theseus.Framework.SelectionMode
import Award
import Queue
import Stamp
import Stamped
import Changed
import Search
import Cursor

/- The generated modules come from tests/framework_import.py. No declaration
IDs, physical addresses or source coordinates are inputs to these checks. -/
namespace checks
open Theseus Theseus.Framework

def bonus := cpp_select% (select award_declarations (.free "award") "int (int &)")
example : bonus.signature = ⟨[(.int, true)], .int, false, false⟩ := rfl

def pop := cpp_select% (select queue_declarations (.method "IntQueue" "try_pop"))
example : pop.signature.params = [(.ptr (.record "IntQueue"), false), (.int, true)] := rfl
example : accepted (pop.check {pop.signature with result := .int}) = false := rfl
example : accepted (field queue_declarations "IntQueue" "missing") = false := rfl

def owner := "stationery::Stamp"
def ctor := cpp_select% (select stamp_declarations (.constructor owner) "void (int) noexcept")
def dtor := cpp_select% (select stamp_declarations (.destructor owner))
def delta := cpp_select% (field stamp_declarations owner "delta")
def output := cpp_select% (select stamp_declarations (.method owner "apply") "int (int &) const noexcept")
def observe := cpp_select% (select stamp_declarations (.method owner "apply") "int () const noexcept")

theorem linked : Header.Linked stamp stamped := by constructor <;> first | rfl | decide
example : ctor.fn.nonThrowing = true := rfl
example : (cpp_select% (destructor delta.layout)).val.key = dtor.key := rfl
example : (delta.link linked).field.ty = .int := rfl
example : (cpp_select% (field stamped_declarations owner "delta")).field = delta.field := rfl
example : (cpp_select% (output.check ⟨[(.ptr (.record owner), false), (.int, true)],
    .int, true, false⟩)).val.key = output.key := rfl
example : (output.link linked).signature = output.signature := output.signature_link linked
example : stamped.funcs.find? (·.name == output.key) = some output.fn := (output.link linked).found
example : (cpp_select% (select stamped_declarations (.method owner "apply") none observe.key)).fn =
    observe.fn := rfl
example : accepted (select stamp_declarations (.method owner "apply") "int () noexcept") = false := rfl
example : accepted (output.check observe.signature) = false := rfl

private def receiver (obj : Param) : Expr → Bool
  | .unary _ "&" false (.cast _ "NoOp" (.var _ id)) => obj.id == id
  | _ => false

/-- The two identically spelled names are distinct. The return reads the outer one. -/
def uses : Stmt → Bool
  | .block [.seq [.decl outer _], .seq [.decl obj (.construct _ make _)],
      .block [.seq [.decl inner _],
        .branch (.binary _ _ (.call _ first [r1, .var _ x]) _) _ _],
      .seq [.decl copy (.call _ second [r2, .var _ y])],
      .ret (some (.binary _ _ (.binary _ _ (.cast _ _ (.var _ z)) (.cast _ _ (.var _ w)))
        (.call _ last [r3])))] =>
    receiver obj r1 && receiver obj r2 && receiver obj r3 &&
    [outer.id, obj.id, inner.id, copy.id].eraseDups.length == 4 &&
    x == inner.id && y == outer.id && z == copy.id && w == outer.id &&
    make == ctor.key && first == output.key && second == output.key && last == observe.key
  | _ => false

example : uses (cpp_select% (definition stamped "main")).fn.body = true := rfl

def findCursor := cpp_select% (select search_declarations (.free "cursor_index")
  "unsigned int (unsigned int (&)[2], const Range<unsigned int> &)")
theorem cursorLink : Header.Linked search cursor := by constructor <;> first | rfl | decide
example : (findCursor.link cursorLink).signature.params =
    [(.array .uint 2, true), (.record "search::Range<unsigned int>", true)] := rfl
example : (cpp_select% (field search_declarations "search::Range<unsigned int>" "key")).field.ty =
    .uint := by rfl'
example : (cpp_select% (field search_declarations "search::Range<int>" "key")).field.ty =
    .int := by rfl'
example : (cpp_select% (field search_declarations "search::Cursor<int, 2>" "pos")).field.ty =
    .ptr .int := by rfl'
example : accepted (select search_declarations (.free "cursor_index")
    "unsigned int (int (&)[4], const Range<int> &)" findCursor.key) = false := rfl

-- A fresh translation of the same interface with an extra increment
-- still selects, but cannot link the old body. Separate terminating paths
-- distinguish the outcomes. No bounded test proves universal safety.
example : accepted (select changed_declarations (.method owner "apply") none output.key) = true := rfl

example : ¬ Header.Linked stamp changed := by
  intro h
  have e := (output.link h).found
  cases e

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
example : OutcomeOf stamped (.normal 26) := Library.Execution.witness 500 (by decide +kernel)
example : ¬ Logic.VerifiedMain changed (· = 26) (fun _ => False) := by
  intro h
  have w : OutcomeOf changed (.normal 1) := Library.Execution.witness 500 (by decide +kernel)
  exact (by decide : (1 : Int) ≠ 26) (Outcome.normal.inj (h.only w))

end checks
