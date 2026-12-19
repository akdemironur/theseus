import Theseus.Library.Ring.IteratorMove
import Theseus.Library.Ring.PopEntry

/-! Equal and unequal positions in the same ring. The enabled assertion
checks pointer identity before either index is compared. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def equalName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEeqILb0EEEbRKNS2_IS6_XT_EEE"
def unequalName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEneILb0EEEbRKNS2_IS6_XT_EEE"

def otherArg (id : String) (right : IteratorSite) := Method.Arg.record id iteratorName right.loc

namespace Source

def fromOther (site id : String) (ty : Ty) : Expr :=
  .cast (info site ty) "LValueToRValue" (.member (info site ty .lvalue)
    (.var (info site (.record iteratorName) .lvalue) "d1") id)

def sameRing : Expr :=
  let site := "1060:9"
  let ty := Ty.ptr (.record ringName)
  .cast (info site .bool) "NoOp" (.binary (info site .bool) "=="
    (iteratorRead site parentId ty) (fromOther site parentId ty))

def assertSame : Stmt :=
  .eval (.cond (info "1060:9" .void) sameRing (skipAssert "1060:9") (failAssert "1060:9"))

def equalPosition : Expr :=
  .binary (info "1060:52" .bool) "==" (iteratorRead "1060:52" indexId .ulong)
    (fromOther "1060:67" indexId .ulong)

def compareAddress : Expr :=
  .unary (info "1068:26" (.ptr (.record iteratorName))) "&" false
    (iteratorSelf "1068:20" "1068:21")

def compareOther : Expr := .var (info "1068:29" (.record iteratorName) .lvalue) "d2"

def comparator : Expr := .call (info "1068:20" .bool) equalName [compareAddress,compareOther]

def unequal : Expr := .unary (info "1068:16" .bool) "!" false comparator

variable {p : Program}

theorem equal_def (link : Header.Linked library p) (right : IteratorSite) :
    p.funcs.find? (·.name == equalName) = some (iteratorMethod equalName (otherArg "d1" right)
      .bool [assertSame,.ret (some equalPosition)]) := link.function rfl

theorem unequal_def (link : Header.Linked library p) (right : IteratorSite) :
    p.funcs.find? (·.name == unequalName) = some (iteratorMethod unequalName (otherArg "d2" right)
      .bool [.ret (some unequal)]) := link.function rfl

end Source

namespace Cursor
variable {p : Program} {m : Memory} {a : Addr} {b c r u : Block} {it other : IteratorSite}
  {j t : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

abbrev compareBody (it other : IteratorSite) (m : Memory) :=
  iteratorBody it (otherArg "d1" other) m

theorem otherField {id : String} {d : Addr} {z : Block} {g : Nat} {ty : Ty} {v : Value}
    (right : Cursor other m a t r u) (binding : Counts.binding r id d)
    (cell : Slot m d z g ty .live v) (init : v ≠ .uninit) (site : String) :
    let mid := compareBody it other m
    Eval p (Source.fromOther site id ty) mid v mid := by
  intro mid
  obtain ⟨f,found,addr⟩ := binding
  have obj : Cursor other mid a t r u := right.inside
  have member : mid.member (.loc other.loc) id = .ok (.loc d) := by
    simp [Memory.member,obj.receiver.recordAt,found,addr,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact eval_read (Eval.member (Eval.var Method.record) member) (Method.slot cell) init

theorem same_parent (left : Cursor it m a j b c) (right : Cursor other m a t r u) :
    let mid := compareBody it other m
    Eval p Source.sameRing mid (boolean true) mid := by
  intro mid
  obtain ⟨_,slot⟩ := right.target
  have compute : binaryOp mid .bool "==" (.ptr a) (.ptr a) = .ok (mid,boolean true) := by
    simp [binaryOp,show isAssign "==" = false from rfl,binaryValue,Memory.relative_self,comparison,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  have specified : mid.unspecifiedEq a a = false := by
    unfold Memory.unspecifiedEq
    cases mid.completeExtent a.block with
    | none => rfl
    | some pair => cases pair; simp
  refine Eval.cast (v := boolean true) ?_ (by decide) rfl
  refine Eval.both (fun _ _ => rfl)
    (left.readParent (arg := otherArg "d1" other) (by change "d1" ≠ "this"; decide) _)
    (right.otherField right.parent slot (by intro eq; cases eq) _) ?_ ?_
  · intro k vs
    change [applyBinary (Source.info "1060:9" .bool) "==" false k (.ptr a :: .ptr a :: vs) mid] ++
      (if true && mid.unspecifiedEq a a then [.live k (boolean true :: vs) mid] else []) = _
    simp [applyBinary,operands,Source.info,compute,specified]
  · intro k vs
    change [applyBinary (Source.info "1060:9" .bool) "==" true k (.ptr a :: .ptr a :: vs) mid] ++
      (if true && mid.unspecifiedEq a a then [.live k (boolean true :: vs) mid] else []) = _
    simp [applyBinary,operands,Source.info,compute,specified]

theorem assert_same (left : Cursor it m a j b c) (right : Cursor other m a t r u) :
    Exec p Source.assertSame (compareBody it other m) (compareBody it other m) := by
  intro k vs
  let mid := compareBody it other m
  let site := "1060:9"
  let good := Source.skipAssert site
  let bad := Source.failAssert site
  let select := Instr.choose (Source.info site .void) [.eval good] [.eval bad]
  refine To.step (u := .live (.eval (.cond (Source.info site .void) Source.sameRing good bad) ::
    .drop :: k) vs mid) rfl rfl ?_
  refine To.step (u := .live (.eval Source.sameRing :: select :: .drop :: k) vs mid) rfl rfl ?_
  refine (left.same_parent right _ _).trans ((To.choose (b := true) rfl).trans ?_)
  refine To.step (u := .live (.eval (.lit (Source.info site .int) 0) ::
    .cast (Source.info site .void) "ToVoid" :: .drop :: k) vs mid) rfl rfl ?_
  refine To.step (u := .live (.cast (Source.info site .void) "ToVoid" :: .drop :: k)
    (literal (Source.info site .int) 0 :: vs) mid) rfl rfl ?_
  refine To.step (u := .live (.drop :: k) (.unit :: vs) mid) rfl rfl ?_
  exact Segment.one rfl rfl

theorem equal (link : Header.Linked library p) (left : Cursor it m a j b c)
    (right : Cursor other m a t r u)
    (hd : gather order stack = ([.ptr it.loc,.loc other.loc],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i equalName order :: k) stack m)
      (.live k (boolean ((j : Int) == (t : Int)) :: vs) (Method.padded m 1)) := by
  have eval : Eval p Source.equalPosition (compareBody it other m) (boolean ((j : Int) == (t : Int)))
      (compareBody it other m) :=
    Eval.binary (x := j) (y := t)
      (left.readPosition (arg := otherArg "d1" other) (by change "d1" ≠ "this"; decide) _)
      (right.otherField right.index right.position (by intro e; cases e) _) rfl rfl rfl rfl
  refine (iterator_enter left.receiver rfl (Source.equal_def link other)
    ⟨_,right.receiver.element⟩ hd phase space).trans ?_
  refine (left.assert_same right _ _).trans ((Arguments.ret eval).trans ?_)
  exact iterator_leave (arg := otherArg "d1" other) (cost := 0) rfl

theorem compare (link : Header.Linked library p) (left : Cursor it m a j b c)
    (right : Cursor other m a t r u) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    let mid := iteratorBody it (otherArg "d2" other) m
    To p (.live (.eval Source.comparator :: k) vs mid)
      (.live k (boolean ((j : Int) == (t : Int)) :: vs) (Method.padded mid 1)) := by
  intro mid
  have here : Cursor it mid a j b c := left.inside
  have there : Cursor other mid a t r u := right.inside
  have self : Eval p Source.compareAddress mid (.ptr it.loc) mid := by
    apply Object.addressOf _ (by simp [Memory.address,here.receiver.element,here.direct,
      Bind.bind,Except.bind,Pure.pure,Except.pure])
    exact iteratorSelf left.receiver (arg := otherArg "d2" other) (by change "d2" ≠ "this"; decide)
      "1068:20" "1068:21"
  have arg : Eval p Source.compareOther mid (.loc other.loc) mid := Eval.var Method.record
  refine Arguments.call2 (C := fun state => To p state (.live k
      (boolean ((j : Int) == (t : Int)) :: vs) (Method.padded mid 1)))
    (fun _ _ step rest => step.trans rest) ?_ self arg ?_
  · exact Segment.next (w := []) (v := []) (fun _ _ => rfl)
  · intro order args hd
    exact here.equal link there hd phase
      (by simpa [mid,Memory.enter,Method.frame_size,otherArg,Method.Arg.cost] using space)

theorem unequal (link : Header.Linked library p) (left : Cursor it m a j b c)
    (right : Cursor other m a t r u)
    (hd : gather order stack = ([.ptr it.loc,.loc other.loc],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i unequalName order :: k) stack m)
      (.live k (boolean (j != t) :: vs) (Method.padded m 2)) := by
  let tail := Instr.jump .ret :: exitCode unequalName .bool k
  let cmd := Instr.unary (Source.info "1068:16" .bool) "!" false
  let mid := iteratorBody it (otherArg "d2" other) m
  refine (iterator_enter left.receiver rfl (Source.unequal_def link other)
    ⟨_,right.receiver.element⟩ hd phase (by change m.blocks.size + 1 ≤ 2^31; omega)).trans ?_
  refine To.step (u := .live (.eval Source.unequal :: tail) vs mid) rfl rfl ?_
  refine To.step (u := .live (.eval Source.comparator :: cmd :: tail) vs mid) rfl rfl ?_
  refine (left.compare (k := cmd :: tail) link right (fun m v => phase m v) space).trans ?_
  refine To.step (u := .live tail (boolean (j != t) :: vs) (Method.padded mid 1)) ?_ rfl ?_
  · by_cases eq : j = t
    · subst t
      simp only [beq_self_eq_true,bne_self_eq_false]
      rfl
    · rw [beq_eq_false_iff_ne.mpr (show (j : Int) ≠ t by omega),bne_iff_ne.mpr eq]
      rfl
  exact iterator_leave (arg := otherArg "d2" other) (cost := 1) rfl

end Cursor
end Theseus.Library.Ring
