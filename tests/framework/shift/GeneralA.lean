import DirectA

/-! One manually parameterized method proof. The field substitution
    describes a family of syntax trees. Each use must select a complete
    definition and layout from its own program and match this family.
    The proof runs the operational rules in that program. -/
noncomputable section
namespace GeneralA
open Theseus Theseus.Framework Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Accumulator (Site Bound advanceDef valueDef cls increment after next next_bound
  response concrete)
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s : Site} {n : Int}
  {f : Framework.Member p} {d : Definition p}

/-- Reuse the native syntax, including locations, with a field parameter.
    Only the syntactic substitution of statements is used. -/
def fn (id : String) : Func :=
  let sub : Transport.Shift := ⟨cls,valueDef.field.id,id⟩
  {advanceDef.fn with body := sub.stmt advanceDef.fn.body}

structure Realizes (d : Definition p) (f : Framework.Member p) : Prop where
  key : d.key = advanceDef.key
  code : d.fn = fn f.field.id
  owner : f.layout.owner = cls
  single : f.layout.record.fields = [f.field]
  plain : f.field.isRef = false
  int : f.field.ty = .int

def header (f : Framework.Member p) (s : Site) : Block :=
  {s.header with fields := f.layout.record.fields.map fun x =>
    ⟨x.id,x.isRef,some s.field,0⟩}

def image (f : Framework.Member p) (s : Site) (cells : Std.TreeMap Nat Value) : Block :=
  {s.image cells with ty := some f.field.ty}

structure Support (f : Framework.Member p) (m : Memory) (s : Site) : Prop where
  direct : Method.Direct m s.loc (header f s) f.layout.owner
  before : s.root < s.member
  member : ∃ cells, m.blocks[s.member]? = some (some (image f s cells))

theorem locate (ok : Realizes d f) (support : Support f m s) (cell : DirectA.Cell m s n) :
    Located m cls s.loc .none f.field.id s.field (s.storage m) 0 .int (.num n) := by
  have root := support.direct
  rw [ok.owner] at root
  refine ⟨ReceiverField.inside (member := ⟨f.field.id,false,some s.field,0⟩)
    root ?_ rfl trivial,cell,by simp⟩
  simp [header,ok.single,ok.plain]

def selected (ok : Realizes d f) : Definition p :=
  ⟨advanceDef.key,fn f.field.id,by rw [← ok.key, ← ok.code]; exact d.found⟩

theorem stepRun (ok : Realizes d f) (support : Support f m s)
    (cell : DirectA.Cell m s n) (range : Bound n) :
    MethodRun (selected ok) s.loc .none m (after m s n) (response n) := by
  have field := locate ok support cell
  have root := support.direct
  rw [ok.owner] at root
  by_cases full : n = 10
  · simp only [response,after,full,↓reduceIte]
    cpp_guard_invoke root
    apply Guarded.early
    · exact methodBinary field.read (methodLiteral (x := 10) rfl) rfl rfl rfl rfl rfl (methodEq full)
    · exact Eval.lit
    · rfl
  · simp only [response,after,full,↓reduceIte]
    unfold increment
    have fits : Fits (n+1) := by unfold Bound at range; unfold Fits; omega
    cpp_guard_invoke root
    apply Guarded.allow
    · exact methodBinary field.read (methodLiteral (x := 10) rfl) rfl rfl rfl rfl rfl (methodNe full)
    refine Guarded.last (field.assign ?_) Eval.lit
    exact Eval.add rfl (fun _ _ => rfl) field.read (methodLiteral (x := 1) rfl) fits

theorem preserve (support : Support f m s)
    (frame : Changes m out 1 (fun j => n ≠ 10 ∧ j = s.member)) : Support f out s := by
  have lt : s.root < m.blocks.size :=
    (Array.getElem?_eq_some_iff.mp support.direct.present).choose
  have root := frame.same s.root lt (fun bad => Nat.ne_of_lt support.before bad.2)
  refine ⟨support.direct.transport root (frame.runtime support.direct.runtime),support.before,?_⟩
  obtain ⟨cells,stored⟩ := support.member
  obtain ⟨newCells,present⟩ := frame.shape _ _ stored
  exact ⟨newCells,present⟩

/-- The view changes only in how it recognizes the physical layout. -/
theorem provider {supports : Memory → Site → Prop} (ok : Realizes d f)
    (rep : ∀ m s, supports m s ↔ Support f m s) :
    Accumulator.Advance p d.key {concrete with supports := supports} := by
  rw [ok.key]
  intro γ m s n i k vs support range ordinary room
  have live := (rep m s).mp support
  dsimp only [concrete]
  apply Rule.inspect DirectA.inspect
  intro cell
  refine Rule.lift (exit := .value (response n)) (out := after m s n)
    (stepRun ok live cell range i k vs [0] (.ptr s.loc :: vs) rfl ordinary room) ?_
  dsimp only [Accumulator.result]
  iintro H
  imod DirectA.update cell $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  have changed := DirectA.effects cell
  exact ⟨rfl,rfl,next_bound range,(rep _ s).mpr (preserve live changed),changed⟩

theorem original : Realizes advanceDef valueDef := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sourceRep (m : Memory) (s : Site) :
    Accumulator.Supports m s ↔ Support valueDef m s :=
  ⟨fun h => ⟨h.direct,h.before,h.member⟩,fun h => ⟨h.direct,h.before,h.member⟩⟩

theorem source : Accumulator.Advance Pair.a advanceDef.key concrete :=
  provider original sourceRep

def targetField := ShiftTest.aMapped.link Pair.Bindings.combinedBA.link

theorem shifted (lookup : DirectA.Lookup Pair.clientBA) :
    Realizes (DirectA.selected lookup) targetField := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem targetRep (m : Memory) (s : Site) :
    TransportSource.SupportsA m s ↔ Support targetField m s :=
  ⟨fun h => ⟨h.direct,h.before,h.member⟩,fun h => ⟨h.direct,h.before,h.member⟩⟩

theorem applyTarget (lookup : DirectA.Lookup Pair.clientBA) :
    Accumulator.Advance Pair.clientBA ShiftTest.aShifted.key TransportSource.viewA :=
  provider (shifted lookup) targetRep

theorem target :
    Accumulator.Advance Pair.clientBA ShiftTest.aShifted.key TransportSource.viewA :=
  applyTarget DirectA.lookupBA

/-- Matching the signature or method name alone misses the stale field. -/
theorem rejectStale : ShiftTest.aShifted.fn ≠ fn valueDef.field.id := by
  intro bad
  have moved := congrArg DirectA.guardId bad
  exact (by decide : some targetField.field.id ≠ some valueDef.field.id) moved

#print axioms locate
#print axioms stepRun
#print axioms preserve
#print axioms provider
#print axioms original
#print axioms sourceRep
#print axioms source
#print axioms shifted
#print axioms targetRep
#print axioms applyTarget
#print axioms target
#print axioms rejectStale
end GeneralA
