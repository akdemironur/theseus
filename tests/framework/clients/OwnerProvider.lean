import OwnerTransfer
import Replace

/-! All four OwnerCell methods from the standalone B header, discharging
    the public contract at the same representation and method names. -/
noncomputable section
namespace Owner.Provider
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
open Theseus.Framework (select)
open OwnerDestroy
local bi (IProp CppGF)

def getter := cpp_select% (select Pair.b_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def names : Names := ⟨Move.selected.key,getter.key,OwnerReset.reset.key,dropB.call.key⟩
def concrete := Move.view Move.localIds.field

variable {m : Memory} {s : Unique.Site} {q : Unique.Point} {i : Info} {k : Code}
  {stack vs : Stack} {order : List Nat}

theorem toOld (h : Move.Support Move.localIds.field m s q) : Supports m s q :=
  ⟨h.nz,h.before,h.header,h.member,h.target⟩
theorem fromOld (h : Supports m s q) : Move.Support Move.localIds.field m s q :=
  ⟨h.nz,h.before,h.header,h.member,h.target⟩

theorem destroy : Destroy Pair.b names.destroy concrete := by
  intro γ m s x k vs sup room
  exact destroyRule (h := x) γ k vs (toOld sup) room

theorem readBody :
    Pair.b.funcs[2]? = some getter.fn ∧
    (Framework.Occurrence.Node.stmt getter.fn.body).atPath [0,0,0] =
      some (.expr (Move.localIds.read "13:38")) ∧
    getter.fn = ⟨getter.key,[⟨"this",.ptr (.record Move.cls),false⟩],.ptr .int,
      .seq [.block [.ret (some (Move.localIds.read "13:38"))]],true⟩ :=
  ⟨rfl,rfl,rfl⟩

variable {p : Program} {a : Move.Ids}

def Reads (p : Program) (a : Move.Ids) : Prop :=
  p.funcs.find? (·.name == getter.key) =
    some ⟨getter.key,[⟨"this",.ptr (.record Move.cls),false⟩],.ptr .int,
      .seq [.block [.ret (some (a.read "13:38"))]],true⟩

theorem observe (lookup : Reads p a) (h : Move.Ready a.field m s q) :
    Method.Observation p m s.loc getter.key .none (Unique.ptr q) := by
  refine Method.observe (result := .ptr .int) (e := a.read "13:38")
    h.direct (.inl rfl) trivial rfl lookup ?_
  exact eval_read (Eval.member (h.direct.self trivial)
    (h.direct.inside.member (f := ⟨a.field,false,some s.field,0⟩)
      (by simp [Move.site,OneField.Site.header]; rfl) rfl))
    (Method.slot h.slot) (Unique.ptr_readable q)

theorem getRule (lookup : Reads p a) : Get p names.get (Move.view a.field) := by
  intro γ m s x k vs sup ordinary room i order stack args
  change Move.Support a.field m s (Unique.targetOf x) at sup
  dsimp only [Move.view]
  apply Rule.inspect sup.read
  intro src
  refine Rule.lift (out := Method.padded m 1) (exit := .value (Unique.ptr (Unique.targetOf x)))
    (observe lookup src i order stack vs k args ordinary room) ?_
  dsimp only [kept,Move.view]
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply Move.padding src.slot.runtime $$ W
  ipureintro
  exact ⟨rfl,rfl,rfl,src.pad.support,Changes.holes _ _ _⟩

theorem get : Get Pair.b names.get concrete :=
  getRule (a := Move.localIds) (getter.found.trans (congrArg some readBody.2.2))

open OwnerReset
private theorem release (src : Source.Selected p Source.rest) (dtor : dropB.In p 0 1)
    (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    Segment p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (output m s q none 7))
      [.entered ⟨⟨m.blocks.size+2,0⟩,0,dropB.call.key⟩] := by
  rw [← event m s q]
  have localRoom : (inside m s).blocks.size + 4 ≤ 2^31 := by rw [depth]; omega
  have later := retiring h
  have spare : (adopted (cleared m s q) q).blocks.size + 1 ≤ 2^31 := by
    rw [adopted_size,cleared_size]; omega
  refine (enter src h args ordinary (by omega)).trans ?_
  refine (reserve h (by omega)).trans ?_
  refine (construct src (by rw [depth]; omega)
    (Method.runtime h.field.runtime) localRoom).trans ?_
  refine (writeField h _ _).trans (returning.trans ((queued later).trans ?_))
  refine (Nested.enter dtor later spare).trans (w := []) ?_
  refine (Nested.body later _ _).trans ((Nested.teardown later).trans ?_)
  exact (expired (held h) later.retired).trans (finish h Source.rest)

private theorem replaceLive {j : Nat} (src : Source.Selected p Source.rest)
    (h : Ready m s q) (target : Unique.Target m (some j))
    (null : m.blocks[0]? = some none)
    (args : gather order stack = ([.ptr s.loc,.ptr ⟨j,0⟩],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (output m s q (some j) 2)) := by
  refine (Replace.enter src h target null args ordinary room).trans ?_
  rw [Replace.old src (Source.info "30:5" .void) "30:12" "31:5" "31:11" (by rw [src.form]; rfl)]
  refine (Replace.dropOld h "30:12" _ _ _).trans ?_
  exact (Replace.assign (u := .none) h trivial trivial "31:5" "31:11" _ _).trans Replace.oldExit

theorem resetIn (src : Source.Selected p Source.rest) (dtor : dropB.In p 0 1) :
    Reset p names.reset names.destroy concrete := by
  intro γ m s x y k vs sup target null ordinary room i order stack args
  have path (h : Ready m s (Unique.targetOf x)) :
      Segment p (.live (.invoke i reset.key order :: k) stack m)
        (.live k (.unit :: vs) (output m s (Unique.targetOf x) (Unique.targetOf y) (resetCost y)))
        (resetEvents names.destroy m y) := by
    cases y with
    | none => exact release src dtor h args ordinary room
    | some entry =>
      obtain ⟨j,n⟩ := entry
      exact replaceLive (j := j) src h target (null (by simp)) args ordinary room
  dsimp only [concrete,Move.view]
  apply (Replace.liftReplacement (x := x) (y := y) (γ := γ)
    (toOld sup) target path).consequence
  · iintro H
    iframe H
  intro e out ev
  iintro ⟨%result,R⟩
  iframe R
  ipureintro
  obtain ⟨exit,events,ready,post⟩ := result
  exact ⟨exit,events,fromOld ready.supports,post⟩

theorem resetRule : Reset Pair.b names.reset names.destroy concrete :=
  resetIn Source.selected validB

theorem destroyIn (dtor : dropB.In p 0 1) :
    Destroy p names.destroy concrete := by
  intro γ m s x k vs sup room
  have held := toOld sup
  dsimp only [concrete,Move.view]
  apply Rule.inspect (Supports.read (h := x) held)
  intro ready
  refine Rule.lift (out := finished m s (Unique.targetOf x)) (exit := .fall)
    ((Nested.enter dtor ready room).trans
      ((Nested.body ready _ _).trans (Nested.teardown ready))) ?_
  iintro H
  imod retire (h := x) held ready.retired $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,ready.retired⟩

theorem spec : Spec Pair.b names concrete :=
  ⟨Move.transferB,Move.selfB,get,resetRule,destroy⟩

#print axioms readBody
#print axioms observe
#print axioms get
#print axioms resetIn
#print axioms destroyIn
#print axioms resetRule
#print axioms destroy
#print axioms spec

end Owner.Provider
