import A
import AccumulatorPublic
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Library.Direct
import Theseus.Logic.ManyRules
import Theseus.Logic.CheckedBatch

/-! Proof of the ordinary source implementation. Source commands and
    expressions come from the selected native import. The public rules
    quantify over all caller continuations with ordinary dispatch. -/
namespace Accumulator
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def advanceDef := cpp_select%
  (select Pair.a_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def getDef := cpp_select%
  (select Pair.a_declarations (.method "Accumulator" "get") (some "int () const noexcept"))
def valueDef := cpp_select% (field Pair.a_declarations "Accumulator" "value")
def cls := valueDef.layout.owner

theorem layoutA :
    Pair.a.records[0]? = some valueDef.layout.record ∧ valueDef.slot = 0 ∧
    valueDef.layout.record.fields = [valueDef.field] ∧ valueDef.field.ty = .int ∧
    valueDef.field.isRef = false ∧ valueDef.layout.record.dtor = none ∧
    Pair.a.funcs[1]? = some advanceDef.fn ∧ Pair.a.funcs[2]? = some getDef.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def exprAt (d : Definition Pair.a) (path : List Nat) : Option Expr :=
  match (Occurrence.Node.stmt d.fn.body).atPath path with
  | some (.expr e) => some e
  | _ => none

def guardPath := [0,0,0,0,0]
def guardMember := (exprAt advanceDef guardPath).get (by rfl)
def guardOccurrence : Occurrence.At Pair.a ⟨``Pair.a,guardPath⟩ advanceDef.key
    advanceDef.signature 1 (.expr guardMember) :=
  ⟨advanceDef,rfl,layoutA.2.2.2.2.2.2.1,rfl,rfl⟩

def guardExpr := (exprAt advanceDef [0,0,0]).get (by rfl)
def writeExpr := (exprAt advanceDef [0,1,0]).get (by rfl)
def getExpr := (exprAt getDef [0,0,0]).get (by rfl)

def memberKey : Expr → Option String
  | .member _ _ id => some id
  | _ => none

theorem fieldUses :
    memberKey guardMember = some valueDef.field.id ∧
    (exprAt advanceDef [0,1,0,0]).bind memberKey = some valueDef.field.id ∧
    (exprAt advanceDef [0,1,0,1,0,0]).bind memberKey = some valueDef.field.id ∧
    (exprAt getDef [0,0,0,0]).bind memberKey = some valueDef.field.id := ⟨rfl,rfl,rfl,rfl⟩

structure Site where
  id : String
  root : Nat
  member : Nat

def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Site.field (s : Site) : Addr := ⟨s.member,0⟩
def Site.header (s : Site) : Block :=
  { storage := .auto, ty := some (.record cls), localDecl := some s.id,
    size := 1, fill := .uninit, cells := ∅, recordBytes := 4,
    fields := [⟨valueDef.field.id,false,some s.field,0⟩] }
def Site.image (s : Site) (cells : Std.TreeMap Nat Value) : Block :=
  { storage := .member, ty := some valueDef.field.ty, position := some (s.root,0),
    size := 1, fill := .uninit, cells }

def Site.storage (s : Site) (m : Memory) : Block := m.blocks[s.member]?.join.getD default

structure Supports (m : Memory) (s : Site) : Prop where
  direct : Method.Direct m s.loc s.header cls
  before : s.root < s.member
  member : ∃ cells, m.blocks[s.member]? = some (some (s.image cells))

structure Ready (m : Memory) (s : Site) (n : Int) : Prop extends Supports m s where
  slot : Slot m s.field (s.storage m) 0 .int .live (.num n)

variable {m : Memory} {s : Site} {n : Int}

abbrev inside (m : Memory) (s : Site) := Method.body cls s.loc .none m

theorem Ready.field (h : Ready m s n) :
    (inside m s).member (.loc s.loc) valueDef.field.id = .ok (.loc s.field) :=
  h.direct.inside.member (f := ⟨valueDef.field.id,false,some s.field,0⟩) rfl rfl

theorem Ready.getExpr (h : Ready m s n) :
    Eval Pair.a Accumulator.getExpr (inside m s) (.num n) (inside m s) :=
  eval_read (Eval.member (h.direct.self trivial) h.field) (Method.slot h.slot) (by simp)

theorem Ready.guard (h : Ready m s n) :
    Eval Pair.a guardExpr (inside m s) (boolean (n == 10)) (inside m s) := by
  refine Eval.binary (x := n) (y := 10) ?_ Eval.lit rfl rfl rfl rfl
  exact eval_read (Eval.member (h.direct.self trivial) h.field) (Method.slot h.slot) (by simp)

def increment (m : Memory) (s : Site) (n : Int) :=
  put m s.field (s.storage m) (.num (n+1))

def after (m : Memory) (s : Site) (n : Int) :=
  Method.padded (if n = 10 then m else increment m s n) 1

theorem Ready.write (h : Ready m s n) (range : Bound n) (ok : n ≠ 10) :
    Eval Pair.a writeExpr (inside m s) (.loc s.field) (inside (increment m s n) s) := by
  have incr : n+1 ≤ 10 := by unfold Bound at range; omega
  have fits : Fits (n+1) := by unfold Bound at range; unfold Fits; omega
  unfold increment inside
  rw [← Method.put_body h.slot]
  refine eval_assign ?_ (Eval.member (h.direct.self (arg := .none) trivial) h.field) (Method.slot h.slot)
    (v := .num (n+1))
  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits
  exact eval_read (Eval.member (h.direct.self trivial) h.field) (Method.slot h.slot) (by simp)

def stmtAt (path : List Nat) : Option Stmt :=
  match (Occurrence.Node.stmt advanceDef.fn.body).atPath path with
  | some (.stmt stmt) => some stmt
  | _ => none

def refuse := (stmtAt [0,0,1]).get (by rfl)
def finishStmt := (stmtAt [0,2]).get (by rfl)
def tail (k : Code) : Code := .leave :: .endCall advanceDef.key .bool :: .barrier :: k
def rest (k : Code) : Code := .exec (.eval writeExpr) :: .exec finishStmt :: tail k

variable {k : Code} {vs : Stack}

theorem Ready.test (i : Info) (h : Ready m s n) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To Pair.a (.live (.invoke i advanceDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live ((if n == 10 then [Instr.exec refuse] else [.exec .skip]) ++ rest k)
        vs (inside m s)) := by
  refine (Method.enter_checked (arg := .none) (cls := cls) (code := advanceDef.fn.body)
    (result := .bool) (barrier := true) rfl advanceDef.found (ordinary _ _) h.direct.runtime room
    trivial h.direct.mostDerived (h.direct.checkCall (.inl rfl)) h.direct.recordName rfl).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval guardExpr ::
    .choose guardExpr.info [.exec refuse] [.exec .skip] :: rest k) vs (inside m s)) rfl rfl ?_
  have test : truth (boolean (n == 10)) = .ok (n == 10) := by cases n == 10 <;> rfl
  exact (h.guard _ _).trans (To.choose test)

private theorem returnValue {v : Value} :
    To Pair.a (.live (.jump .ret :: tail k) (v :: vs) (inside m s))
      (.live k (v :: vs) (Method.padded m 1)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.frame cls s.loc .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

private theorem refusePath :
    To Pair.a (.live (.exec refuse :: rest k) vs (inside m s))
      (.live k (.num 0 :: vs) (Method.padded m 1)) := by
  refine Arguments.block.trans ((Arguments.ret Eval.lit).trans ?_)
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall advanceDef.key .bool ::
      .barrier :: k) (.num 0 :: vs) (inside m s)) rfl rfl ?_
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.num 0 :: vs)
    (Method.frame cls s.loc .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

theorem advance (i : Info) (vs : Stack) (k : Code) (h : Ready m s n) (range : Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To Pair.a (.live (.invoke i advanceDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (response n :: vs) (after m s n)) := by
  refine (h.test i ordinary room).trans ?_
  by_cases eq : n = 10
  · simp only [beq_iff_eq,eq,↓reduceIte,List.cons_append,List.nil_append,response,after]
    exact refusePath
  · simp only [beq_iff_eq,eq,↓reduceIte,List.cons_append,List.nil_append,response,after]
    refine (Exec.skip _ _).trans (((Exec.discard (h.write range eq)) _ _).trans ?_)
    exact (Arguments.ret Eval.lit).trans returnValue

theorem get (i : Info) (vs : Stack) (k : Code) (h : Ready m s n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To Pair.a (.live (.invoke i getDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (.num n :: vs) (Method.padded m 1)) :=
  Method.observe (arg := .none) (result := .int) h.direct (.inl rfl)
    trivial rfl getDef.found h.getExpr i [0] _ vs k rfl ordinary room

theorem changed (h : Ready m s n) :
    Changes m (after m s n) 1 (fun j => n ≠ 10 ∧ j = s.member) := by
  unfold after
  split
  · exact Changes.holes m 1 _
  · rename_i ok
    exact (Changes.write (W := fun j => n ≠ 10 ∧ j = s.member) h.slot (.num (n+1))
      ⟨ok,rfl⟩).trans (Changes.holes _ _ _)

theorem Supports.preserve {out : Memory} {allowed : Nat → Prop} (h : Supports m s)
    (frame : Changes m out 1 allowed) (root : ¬ allowed s.root) : Supports out s := by
  have lt : s.root < m.blocks.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  refine ⟨h.direct.transport (frame.same _ lt root) (frame.runtime h.direct.runtime),h.before,?_⟩
  obtain ⟨cells,present⟩ := h.member
  obtain ⟨newCells,stored⟩ := frame.shape _ _ present
  exact ⟨newCells,stored⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def resources (s : Site) (n : Int) : Batch :=
  [(ownerKey s.root,.owner .auto (.record cls) 1),
   (ownerKey s.member,.owner .member .int 1),
   (cellKey s.field,intEntry 0 n)]

def own (γ : GName) (s : Site) (n : Int) := tickets γ (resources s n)

def concrete : View Site where
  loc := Site.loc
  supports := Supports
  own := own
  writes := fun s j => j = s.member

variable {γ : GName}

theorem Supports.read (h : Supports m s) :
    heap γ m ∗ own γ s n ⊢ ⌜Ready m s n⌝ := by
  simp only [own,resources,tickets]
  iintro ⟨W,-,-,X,-⟩
  have ok : heap γ m ∗ ticket γ (cellKey s.field) (intEntry 0 n) ⊢
      ⌜∃ b, Slot m s.field b 0 .int .live (.num n)⌝ := Indexed.agreement
  ihave %read := ok $$ [$W $X]
  ipureintro
  obtain ⟨b,hb⟩ := read
  have present : m.blocks[s.member]? = some (some b) := hb.present
  refine ⟨h,?_⟩
  rwa [show s.storage m = b by simp [Site.storage,present]]

private theorem padding (rt : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 1) :=
  heap.transport (fun _ _ hb =>
    (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) rt

theorem update (γ : GName) (h : Ready m s n) :
    heap γ m ∗ own γ s n ⊢ |==> (heap γ (after m s n) ∗ own γ s (next n)) := by
  unfold after next
  by_cases eq : n = 10
  · simp only [eq,↓reduceIte]
    iintro ⟨W,X⟩
    imodintro
    iframe X
    iapply padding h.direct.runtime $$ W
  · simp only [eq,↓reduceIte,increment,own,resources,tickets,intEntry]
    iintro ⟨W,H,M,X,-⟩
    have write := Indexed.write (γ := γ) h.slot (w := .num (n+1)) trivial
    simp only [Indexed.cell] at write
    imod write $$ [$W $X] with ⟨W,X⟩
    imodintro
    iframe H M X
    iapply padding (m := put m s.field (s.storage m) (.num (n+1))) h.direct.runtime $$ W

theorem advanceRule : Advance Pair.a advanceDef.key concrete := by
  intro γ m s n i k vs sup range ordinary room
  change Supports m s at sup
  dsimp only [concrete]
  apply Rule.inspect sup.read
  intro h
  refine Rule.lift (exit := .value (response n)) (out := after m s n)
    (advance i vs k h range ordinary room) ?_
  dsimp only [result]
  iintro H
  imod update γ h $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,next_bound range,
    sup.preserve (changed h) (fun bad => Nat.ne_of_lt sup.before bad.2),changed h⟩

theorem getRule : Get Pair.a getDef.key concrete := by
  intro γ m s n i k vs sup range ordinary room
  change Supports m s at sup
  dsimp only [concrete]
  apply Rule.inspect sup.read
  intro h
  refine Rule.lift (exit := .value (.num n)) (out := Method.padded m 1)
    (get i vs k h ordinary room) ?_
  dsimp only [result]
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply padding h.direct.runtime $$ W
  ipureintro
  have frame := Changes.holes m 1 (fun _ => False)
  exact ⟨rfl,rfl,range,sup.preserve frame id,frame⟩

theorem spec : Spec Pair.a advanceDef.key getDef.key concrete := ⟨advanceRule,getRule⟩

theorem nativeLayout :
    Memory.layout Pair.a.records (Pair.a.records.length+1) valueDef.layout.record.fields =
      .ok ⟨4,4,[(0,4)]⟩ := rfl

namespace Witness
/- A local, non-contiguous member with a hole before it. These facts
   concern admissibility at method entry, independent of whole-program
   reachability or the concrete client entry point. -/

def site : Site := ⟨"counter",1,3⟩

def start (n : Int) : Memory :=
  { blocks := #[none,some site.header,none,
      some (site.image ((∅ : Std.TreeMap Nat Value).insert 0 (.num n)))] }

theorem ready (n : Int) : Ready (start n) site n := by
  refine ⟨⟨⟨by decide,rfl,by decide,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,by decide,
    ⟨(∅ : Std.TreeMap Nat Value).insert 0 (.num n),rfl⟩⟩,?_⟩
  exact ⟨by decide,rfl,Nat.zero_lt_succ 0,rfl,rfl,rfl,rfl,trivial,rfl⟩

theorem issue (γ : GName) :
    heap γ {} ⊢ |==> (heap γ (start 9) ∗ own γ site 9) :=
  issue_checked (xs := resources site 9) (by decide) rfl

theorem accepted (i : Info) (vs : Stack) :
    To Pair.a (.live [.invoke i advanceDef.key [0]] (.ptr site.loc :: vs) (start 9))
      (.live [] (.num 1 :: vs) (after (start 9) site 9)) ∧
    (after (start 9) site 9).load (.loc site.field) = .ok (.num 10) ∧
    (after (start 9) site 9).blocks.size = 5 :=
  ⟨advance i vs [] (ready 9) (by unfold Bound; decide) (fun _ _ => rfl) (by decide),rfl,rfl⟩

theorem refused (i : Info) (vs : Stack) :
    To Pair.a (.live [.invoke i advanceDef.key [0]] (.ptr site.loc :: vs) (start 10))
      (.live [] (.num 0 :: vs) (Method.padded (start 10) 1)) :=
  advance i vs [] (ready 10) (by unfold Bound; decide) (fun _ _ => rfl) (by decide)

theorem controls :
    ¬ Bound 11 ∧ ¬ Bound (-1) ∧
    (checkEntry (start 9) (cellKey site.field) (intEntry 1 9)).isSome = false ∧
    (checkBatch (start 9) (resources site 10)).isSome = false ∧
    (checkBatch (after (start 9) site 9) (resources site 9)).isSome = false ∧
    (checkBatch (after (start 9) site 9) (resources site 10)).isSome = true :=
  ⟨by unfold Bound; decide,by unfold Bound; decide,rfl,rfl,rfl,rfl⟩

end Witness

#print axioms layoutA
#print axioms nativeLayout
#print axioms fieldUses
#print axioms advance
#print axioms get
#print axioms changed
#print axioms update
#print axioms spec
#print axioms Witness.issue
#print axioms Witness.accepted
#print axioms Witness.refused
#print axioms Witness.controls
end
end Accumulator
