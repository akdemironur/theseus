import Theseus.Syntax

namespace Theseus.Binding

/-- At a class or array destination we follow the result object. At a
    reference slot we instead follow the designating glvalue. Built-in
    subscripting needs a direct conversion from an array glvalue. -/
inductive Site where
  | result | reference | subscript
  deriving DecidableEq, BEq

/-- A path from an automatic aggregate initializer to one operand.
    A call, a constructor argument and an unrelated operand are barriers. -/
inductive Edge where
  | value | refField | project | indexBase | decay | materialize | barrier
  deriving DecidableEq

/-- N4861 [class.temporary]/6.10 excludes the direct reference element
    of an aggregate initialized by a parenthesized expression-list. -/
def element (form : AggregateForm) (isRef : Bool) : Edge :=
  if isRef then match form with
    | .braces => .refField
    | .parens => .barrier
  else .value

/-- N4861 [dcl.init]/17.6.1, [dcl.init.aggr] and [class.temporary]/6.
    There is no rule crossing a reference field *access*. Initializing a
    reference field starts a fresh search for a qualifying temporary. -/
inductive Path : Site → List Edge → Site → Prop where
  | here : Path s [] s
  | value : Path .result es t → Path .result (.value :: es) t
  | refField : Path .reference es t → Path .result (.refField :: es) t
  | project : Path .reference es t → Path .reference (.project :: es) t
  | indexBase : Path .subscript es t → Path .reference (.indexBase :: es) t
  | decay : Path .reference es t → Path .subscript (.decay :: es) t
  | materialize : Path .result es t → Path .reference (.materialize :: es) t

/-- The frontend invokes this transition as it descends the typed AST.
    Losing the destination is permanent along the rest of that path. -/
def advance : Option Site → Edge → Option Site
  | some .result, .value | some .reference, .materialize => some .result
  | some .result, .refField | some .reference, .project
  | some .subscript, .decay => some .reference
  | some .reference, .indexBase => some .subscript
  | _, _ => none

theorem stopped (es : List Edge) : es.foldl advance none = none := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

theorem path_iff : Path s es t ↔ es.foldl advance (some s) = some t := by
  constructor
  · intro h
    induction h with
    | here => rfl
    | value _ ih | refField _ ih | project _ ih | indexBase _ ih
    | decay _ ih | materialize _ ih => exact ih
  · induction es generalizing s with
    | nil => simp only [List.foldl_nil, Option.some.injEq]; rintro rfl; exact .here
    | cons e es ih =>
      cases s <;> cases e <;> simp only [List.foldl_cons, advance, stopped] <;>
        intro h <;> first | contradiction | constructor; exact ih h

theorem barrier (s t : Site) (pre post : List Edge) :
    ¬Path s (pre ++ .barrier :: post) t := by
  rw [path_iff, List.foldl_append, List.foldl_cons]
  cases pre.foldl advance (some s) with
  | none => simp [advance, stopped]
  | some x => cases x <;> simp [advance, stopped]

theorem paren_reference (s t : Site) (pre post : List Edge) :
    ¬Path s (pre ++ element .parens true :: post) t :=
  barrier s t pre post

theorem brace_reference :
    Path .result (element .braces true :: es) t ↔ Path .reference es t := by
  rw [path_iff, path_iff]
  rfl

/-- The exception applies to the reference element of the class being
    initialized. It does not propagate into a braced by-value subobject. -/
theorem nested_braces (outer : AggregateForm) :
    Path .result (element outer false :: element .braces true :: es) t ↔
      Path .reference es t := by
  rw [path_iff, path_iff]
  rfl

/-- Exactly the paths reaching a reference may upgrade a materialization.
    The object's own initializer then starts another result path. -/
theorem extends_iff :
    Path s (es ++ [.materialize]) .result ↔ Path s es .reference := by
  simp only [path_iff, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases es.foldl advance (some s) with
  | none => simp [advance]
  | some x => cases x <;> simp [advance]

end Theseus.Binding
