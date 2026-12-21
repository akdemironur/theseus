import AlternativeModel

/-! Source effects for the two-field provider, including the two possible
orders of reading the addition and no write at the bound. -/
namespace Accumulator.Alt
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def exprAt (d : Definition Pair.alternative) (path : List Nat) : Option Expr :=
  match (Occurrence.Node.stmt d.fn.body).atPath path with
  | some (.expr e) => some e
  | _ => none

def guardExpr := (exprAt advanceDef [0,0,0]).get (by rfl)
def writeExpr := (exprAt advanceDef [0,1,0]).get (by rfl)
def getExpr := (exprAt getDef [0,0,0]).get (by rfl)

def memberKey : Expr → Option String
  | .member _ _ id => some id
  | _ => none

theorem fieldUses :
    (exprAt advanceDef [0,0,0,0,0,0]).bind memberKey = some baseDef.field.id ∧
    (exprAt advanceDef [0,0,0,0,1,0]).bind memberKey = some acceptedDef.field.id ∧
    (exprAt advanceDef [0,1,0,0]).bind memberKey = some acceptedDef.field.id ∧
    (exprAt advanceDef [0,1,0,1,0,0]).bind memberKey = some acceptedDef.field.id ∧
    (exprAt getDef [0,0,0,0,0]).bind memberKey = some baseDef.field.id ∧
    (exprAt getDef [0,0,0,1,0]).bind memberKey = some acceptedDef.field.id :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def storage (m : Memory) (j : Nat) : Block := m.blocks[j]?.join.getD default

structure Ready (m : Memory) (s : Site) (b x : Int) : Prop extends Supports m s where
  base : Slot m s.base (storage m s.first) 0 .int .live (.num b)
  count : Slot m s.accepted (storage m s.second) 0 .int .live (.num x)

variable {p : Program} {m : Memory} {s : Site} {b x n : Int}
abbrev inside (m : Memory) (s : Site) := Method.body cls s.loc .none m

theorem Ready.fixed (h : Ready m s b x) :
    (inside m s).member (.loc s.loc) baseDef.field.id = .ok (.loc s.base) :=
  h.direct.inside.member (f := ⟨baseDef.field.id,false,some s.base,0⟩) rfl rfl

theorem Ready.mutableField (h : Ready m s b x) :
    (inside m s).member (.loc s.loc) acceptedDef.field.id = .ok (.loc s.accepted) :=
  h.direct.inside.member (f := ⟨acceptedDef.field.id,false,some s.accepted,4⟩) rfl rfl

theorem Ready.getExpr (h : Ready m s b x) (range : Bound (b+x)) :
    Eval p Alt.getExpr (inside m s) (.num (b+x)) (inside m s) := by
  refine Eval.add rfl (fun _ _ => rfl) ?_ ?_ (by unfold Bound at range; unfold Fits; omega)
  · exact eval_read (Eval.member (h.direct.self trivial) h.fixed) (Method.slot h.base) (by simp)
  · exact eval_read (Eval.member (h.direct.self trivial) h.mutableField) (Method.slot h.count) (by simp)

theorem Ready.guard (h : Ready m s b x) (range : Bound (b+x)) :
    Eval p guardExpr (inside m s) (boolean (b+x == 10)) (inside m s) := by
  refine Eval.binary (x := b+x) (y := 10) ?_ Eval.lit rfl rfl rfl rfl
  refine Eval.add rfl (fun _ _ => rfl) ?_ ?_ (by unfold Bound at range; unfold Fits; omega)
  · exact eval_read (Eval.member (h.direct.self trivial) h.fixed) (Method.slot h.base) (by simp)
  · exact eval_read (Eval.member (h.direct.self trivial) h.mutableField) (Method.slot h.count) (by simp)

def increment (m : Memory) (s : Site) (x : Int) :=
  put m s.accepted (storage m s.second) (.num (x+1))

def after (m : Memory) (s : Site) (b x : Int) :=
  Method.padded (if b+x = 10 then m else increment m s x) 1

theorem Ready.write (h : Ready m s b x) (base : 0 ≤ b) (count : 0 ≤ x)
    (range : Bound (b+x)) :
    Eval p writeExpr (inside m s) (.loc s.accepted) (inside (increment m s x) s) := by
  have fits : Fits (x+1) := by unfold Bound at range; unfold Fits; omega
  unfold increment inside
  rw [← Method.put_body h.count]
  refine eval_assign ?_ (Eval.member (h.direct.self (arg := .none) trivial) h.mutableField)
    (Method.slot h.count) (v := .num (x+1))
  refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits
  exact eval_read (Eval.member (h.direct.self trivial) h.mutableField) (Method.slot h.count) (by simp)

def stmtAt (path : List Nat) : Option Stmt :=
  match (Occurrence.Node.stmt advanceDef.fn.body).atPath path with
  | some (.stmt stmt) => some stmt
  | _ => none

def refuse := (stmtAt [0,0,1]).get (by rfl)
def finishStmt := (stmtAt [0,2]).get (by rfl)
def tail (k : Code) : Code := .leave :: .endCall advanceDef.key .bool :: .barrier :: k
def rest (k : Code) : Code := .exec (.eval writeExpr) :: .exec finishStmt :: tail k

variable {k : Code} {vs : Stack}

theorem Ready.test (link : Header.Linked Pair.alternative p) (range : Bound (b+x)) (i : Info) (h : Ready m s b x) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i advanceDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live ((if b+x == 10 then [Instr.exec refuse] else [.exec .skip]) ++ rest k)
        vs (inside m s)) := by
  refine (Method.enter_checked (arg := .none) (cls := cls) (code := advanceDef.fn.body)
    (result := .bool) (barrier := true) rfl (advanceDef.link link).found (ordinary _ _) h.direct.runtime room
    trivial h.direct.mostDerived (h.direct.checkCall (.inl rfl)) h.direct.recordName rfl).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval guardExpr ::
    .choose guardExpr.info [.exec refuse] [.exec .skip] :: rest k) vs (inside m s)) rfl rfl ?_
  have test : truth (boolean (b+x == 10)) = .ok (b+x == 10) := by cases b+x == 10 <;> rfl
  exact (h.guard range _ _).trans (To.choose test)

private theorem returnValue {v : Value} :
    To p (.live (.jump .ret :: tail k) (v :: vs) (inside m s))
      (.live k (v :: vs) (Method.padded m 1)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.frame cls s.loc .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

private theorem refusePath :
    To p (.live (.exec refuse :: rest k) vs (inside m s))
      (.live k (.num 0 :: vs) (Method.padded m 1)) := by
  refine Arguments.block.trans ((Arguments.ret Eval.lit).trans ?_)
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall advanceDef.key .bool ::
      .barrier :: k) (.num 0 :: vs) (inside m s)) rfl rfl ?_
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.num 0 :: vs)
    (Method.frame cls s.loc .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

theorem advance (link : Header.Linked Pair.alternative p) (base : 0 ≤ b) (count : 0 ≤ x)
    (i : Info) (vs : Stack) (k : Code) (h : Ready m s b x) (range : Bound (b+x))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i advanceDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (response (b+x) :: vs) (after m s b x)) := by
  refine (h.test link range i ordinary room).trans ?_
  by_cases eq : b+x = 10
  · simp only [beq_iff_eq,eq,↓reduceIte,List.cons_append,List.nil_append,response,after]
    exact refusePath
  · simp only [beq_iff_eq,eq,↓reduceIte,List.cons_append,List.nil_append,response,after]
    refine (Exec.skip _ _).trans (((Exec.discard (h.write base count range)) _ _).trans ?_)
    exact (Arguments.ret Eval.lit).trans returnValue

theorem get (link : Header.Linked Pair.alternative p) (range : Bound (b+x))
    (i : Info) (vs : Stack) (k : Code) (h : Ready m s b x)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i getDef.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (.num (b+x) :: vs) (Method.padded m 1)) :=
  Method.observe (arg := .none) (result := .int) h.direct (.inl rfl)
    trivial rfl (getDef.link link).found (h.getExpr range) i [0] _ vs k rfl ordinary room

theorem changed (h : Ready m s b x) :
    Changes m (after m s b x) 1 (fun j => b+x ≠ 10 ∧ j = s.second) := by
  unfold after
  split
  · exact Changes.holes m 1 _
  · rename_i ok
    exact (Changes.write (W := fun j => b+x ≠ 10 ∧ j = s.second) h.count (.num (x+1))
      ⟨ok,rfl⟩).trans (Changes.holes _ _ _)

theorem Supports.preserve {out : Memory} {allowed : Nat → Prop} (h : Supports m s)
    (frame : Changes m out 1 allowed) (root : ¬ allowed s.root) : Supports out s := by
  have lt : s.root < m.blocks.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  refine ⟨h.direct.transport (frame.same _ lt root) (frame.runtime h.direct.runtime),
    h.before,h.ordered,?_,?_⟩
  · obtain ⟨_,present⟩ := h.first
    obtain ⟨newCells,stored⟩ := frame.shape _ _ present
    exact ⟨newCells,stored⟩
  · obtain ⟨_,present⟩ := h.second
    obtain ⟨newCells,stored⟩ := frame.shape _ _ present
    exact ⟨newCells,stored⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName}

private theorem openModel {st : State} {Q : Ensures}
    (body : ∀ b x, 0 ≤ b → 0 ≤ x → b+x = n →
      Rule γ p st m (tickets γ (resources s b x)) k vs Q) :
    Rule γ p st m (own γ s n) k vs Q := by
  intro hist post R later
  unfold own
  iintro ⟨W,⟨%b,%x,%facts,T⟩,F⟩
  iapply body b x facts.1 facts.2.1 facts.2.2 hist post R later $$ [$W $T $F]

theorem Supports.read (h : Supports m s) :
    heap γ m ∗ tickets γ (resources s b x) ⊢ ⌜Ready m s b x⌝ := by
  simp only [resources,tickets]
  iintro ⟨W,-,-,B,-,X,-⟩
  have ok (a : Addr) (z : Int) : heap γ m ∗ ticket γ (cellKey a) (intEntry 0 z) ⊢
      ⌜∃ c, Slot m a c 0 .int .live (.num z)⌝ := Indexed.agreement
  ihave %base := ok s.base b $$ [$W $B]
  ihave %count := ok s.accepted x $$ [$W $X]
  ipureintro
  obtain ⟨c,hc⟩ := base
  obtain ⟨d,hd⟩ := count
  have pc : m.blocks[s.first]? = some (some c) := hc.present
  have pd : m.blocks[s.second]? = some (some d) := hd.present
  exact ⟨h,by simpa only [storage,pc,Option.join_some,Option.getD_some] using hc,
    by simpa only [storage,pd,Option.join_some,Option.getD_some] using hd⟩

private theorem padding (rt : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 1) :=
  heap.transport (fun _ _ hb =>
    (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) rt

theorem update (γ : GName) (h : Ready m s b x) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    heap γ m ∗ tickets γ (resources s b x) ⊢ |==>
      (heap γ (after m s b x) ∗ own γ s (next (b+x))) := by
  unfold after next own
  by_cases eq : b+x = 10
  · simp only [ite_eq_left eq]
    iintro ⟨W,T⟩
    imodintro
    isplitl [W]
    · iapply padding h.direct.runtime $$ W
    iexists b,x
    iframe T
    ipureintro
    exact ⟨hb,hx,rfl⟩
  · simp only [ite_eq_right eq,increment,resources,tickets,intEntry]
    iintro ⟨W,H,A,B,C,X,-⟩
    have write := Indexed.write (γ := γ) h.count (w := .num (x+1)) trivial
    simp only [Indexed.cell] at write
    imod write $$ [$W $X] with ⟨W,X⟩
    imodintro
    isplitl [W]
    · iapply padding (m := put m s.accepted (storage m s.second) (.num (x+1))) h.direct.runtime $$ W
    iexists b,(x+1)
    iframe H A B C X
    ipureintro
    exact ⟨hb,by omega,by omega⟩

theorem advanceRule (link : Header.Linked Pair.alternative p) : Advance p advanceDef.key view := by
  intro γ m s n i k vs sup range ordinary room
  change Supports m s at sup
  dsimp only [view]
  apply openModel
  intro b x hb hx val
  subst n
  apply Rule.inspect sup.read
  intro h
  refine Rule.lift (exit := .value (response (b+x))) (out := after m s b x)
    (advance link hb hx i vs k h range ordinary room) ?_
  dsimp only [result]
  iintro H
  imod update γ h hb hx $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,next_bound range,sup.preserve (changed h)
    (fun bad => Nat.ne_of_lt (Nat.lt_trans sup.before sup.ordered) bad.2),changed h⟩

theorem getRule (link : Header.Linked Pair.alternative p) : Get p getDef.key view := by
  intro γ m s n i k vs sup range ordinary room
  change Supports m s at sup
  dsimp only [view]
  apply openModel
  intro b x hb hx val
  subst n
  apply Rule.inspect sup.read
  intro h
  refine Rule.lift (exit := .value (.num (b+x))) (out := Method.padded m 1)
    (get link range i vs k h ordinary room) ?_
  dsimp only [result,own]
  iintro ⟨W,T⟩
  imodintro
  isplitl [W]
  · iapply padding h.direct.runtime $$ W
  isplitr [T]
  · ipureintro
    have frame := Changes.holes m 1 (fun _ => False)
    exact ⟨rfl,rfl,range,sup.preserve frame id,frame⟩
  iexists b,x
  iframe T
  ipureintro
  exact ⟨hb,hx,rfl⟩

theorem spec (link : Header.Linked Pair.alternative p) :
    Spec p advanceDef.key getDef.key view := ⟨advanceRule link,getRule link⟩

#print axioms layout
#print axioms fieldUses
#print axioms advance
#print axioms get
#print axioms update
#print axioms spec

end
end Accumulator.Alt
