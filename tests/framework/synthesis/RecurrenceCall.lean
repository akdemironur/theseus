import RecurrenceActivation
import RecurrenceLoop

/-! Invoke the actual imported free function on an IntList head slot.
This interface starts before parameter binding and ends after both
scopes have been retired and the noexcept barrier has been crossed. -/
namespace Theseus.Tests.RecurrenceChecksum
open Framework Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases RecurrenceSource RecurrenceActivation

variable {m : Memory} {s : Site} {all : List Node} {i : Info} {order : List Nat}
  {k : Code} {args vs : Stack}

def callBase (m : Memory) (s : Site) : Base :=
  ⟨PointerLocal.filled "d15" nodeTy .null,
    {names := [("d15",PointerLocal.addr m)],owned := [m.blocks.size]},
    {names := [("d14",s.field)]},checksum.pair.x,checksum.pair.y⟩

theorem valid (m : Memory) (s : Site) : RecurrenceActivation.Valid (callBase m s) m :=
  ⟨⟨ptrTy,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

def activation (h : Ready m s all) : Env all where
  site := s
  prev := PointerLocal.addr m
  gen := 0
  vars := (callBase m s).locals m
  prevOutside := fun hit => Nat.lt_irrefl _ (h.layout.owned hit)
  varsOutside := fun _ w hit => Nat.lt_asymm ((callBase m s).lower m w) (h.layout.owned hit)
  distinct := fun w => Nat.lt_irrefl _ ((callBase m s).lower m w)

theorem setup (h : Ready m s all) (null : Guarded m) :
    At (activation h) (start all) ((callBase m s).entry m) := by
  let a := callBase m s
  have rt : (a.entry m).constantFloor = none := h.runtime
  have saved : Slot (a.entry m) (PointerLocal.addr m) a.first 0 ptrTy .live (.ptr .null) :=
    ⟨null.nz,a.one m,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
  exact enter (h.transport (fun _ hit => a.prior m (h.layout.owned hit)) rt)
    ((a.prior m (Nat.pos_of_ne_zero null.nz)).trans null) rfl rfl ⟨_,saved⟩
    (Base.live (a := a) (m := m) rt rfl rfl)

theorem prepare (h : Ready m s all) (null : Guarded m)
    (room : m.blocks.size + 3 ≤ 2^31) (given : gather order args = ([.loc s.field],vs)) :
    To program (.live (.invoke i checksumDecl.key order :: k) args m)
      (.live (suffix.map Instr.exec ++ tail checksumDecl.key k) vs ((callBase m s).entry m)) := by
  let a := callBase m s
  have bind : bindParam m.enter ⟨"d14",ptrTy,true⟩ (.loc s.field) =
      .ok (bindRef m "d14" s.field) := by
    have elem : m.enter.element s.field = .ok _ := h.field.element
    simp [bindParam,Memory.bind,elem,Bind.bind,Except.bind]
    rfl
  have found : program.funcs.find? (·.name == checksumDecl.key) =
      some ⟨checksumDecl.key,[⟨"d14",ptrTy,true⟩],.int,.block checksumSite.statements,true⟩ :=
    checksumDecl.found
  refine (RecurrenceActivation.invoke found (by decide) rfl h.runtime bind given).trans ?_
  have first : Exec program (checksumSite.statements[0]'(by decide))
      (bindRef m "d14" s.field).enter (a.firstSite m).before := by
    apply PointerLocal.declare (m := bindRef m "d14" s.field) (id := "d15") (a := .null) (t := nodeTy)
      (by change m.blocks.size < 2^31; omega) null.nz
    exact Eval.cast Eval.lit (by decide) rfl
  let more := suffix.map Instr.exec ++ tail checksumDecl.key k
  let pos := "tests/framework/synthesis/Recurrence.hpp:16:15"
  let pos' := "tests/framework/synthesis/Recurrence.hpp:17:13"
  exact (first _ _).trans (Base.setup (a := a) room pos pos' more vs)

theorem call (h : Ready m s all) (null : Guarded m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.loc s.field],vs)) :
    ∃ out, Ready out s all.reverse ∧ Changes m out (3+all.length) (footprint s all) ∧
      To program (.live (.invoke i checksumDecl.key order :: k) args m)
        (.live k (.num (answer all) :: vs) out) := by
  let a := callBase m s
  have entry := prepare (k := k) (i := i) h null (by omega) given
  have ordinary : Object.Ordinary (tail checksumDecl.key k) := phase
  obtain ⟨mid,ready,changed,_,_,path⟩ := run (vs := vs) (setup h null) bound
    (by rw [Base.size]; omega) ordinary
  have effect : Changes m (RecurrenceActivation.done m mid) (3+all.length) (footprint s all) := by
    refine RecurrenceActivation.frame changed ?_
    rintro j lt (hit|eq|localHit)
    · exact hit
    · exact False.elim (Nat.ne_of_lt lt eq)
    · exact False.elim (Nat.lt_asymm lt (a.lower m localHit))
  have after : Ready (RecurrenceActivation.done m mid) s all.reverse := by
    refine ready.transport ?_ (effect.runtime h.runtime)
    intro j owned
    exact RecurrenceActivation.prior (h.layout.owned (owned.imp_right inside_reverse.mp))
  exact ⟨_,after,effect,entry.trans (path.trans (close (valid m s) changed))⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def post (γ : GName) (m : Memory) (s : Site) (all : List Node) : Ensures :=
  fun exit out ev => iprop(
    ⌜exit = .value (.num (answer all)) ∧ ev = [] ∧
      Changes m out (3+all.length) (footprint s all) ∧
      concrete.live out s all.reverse⌝ ∗ representation γ s all.reverse)

/-- The caller only supplies the public IntList view. Agreement
recovers the exact initial chain. No hypothesis about private slots,
the caller frame, or the order of unrelated arguments is needed. -/
theorem invocation (γ : GName) (live : concrete.live m s all)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) :
    Invocation γ program checksumDecl.key [.loc s.field] m (representation γ s all) k vs
      (post γ m s all) := by
  intro i order stack given
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,ready,changed,path⟩ := call (i := i) h live.2.1 bound room phase given
  refine Rule.lift (out := out) (exit := .value (.num (answer all))) path ?_
  have swap := representation.exchange (γ := γ) h.layout ready
    (fun _ member => .inl (inside_reverse.mp member)) changed.same
  unfold post
  iintro R
  imod swap $$ R with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed,ready.live (changed.dead _ live.2.1)⟩

theorem framed (γ : GName) (live : concrete.live m s all)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.loc s.field],vs)) (R : Assertion) :
    Rule γ program (.live (.invoke i checksumDecl.key order :: k) args m) m
      iprop(representation γ s all ∗ R) k vs
      (fun ex out ev => iprop(post γ m s all ex out ev ∗ R)) :=
  (invocation γ live bound room phase i order args given).frame R

end
#print axioms framed
end Theseus.Tests.RecurrenceChecksum
