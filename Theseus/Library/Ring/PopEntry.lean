import Theseus.Library.Ring.Access
import Theseus.Logic.ManyRules

/-! The upstream removal binds a reference before rotating the head.
The enabled assertion takes the successful branch on every path. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

def popFrontName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9pop_frontEv"

namespace Source

def testNonempty (site : String) : Expr :=
  .cast (info site .bool) "NoOp"
    (.unary (info site .bool) "!" false (.call (info site .bool) emptyName [constAddress site]))

def skipAssert (site : String) : Expr :=
  .cast (info site .void) "ToVoid" (.lit (info site .int) 0)

def failAssert (site : String) : Expr := .call (info site .void) assertionTarget []

def assertNonempty (site : String) : Stmt :=
  .eval (.cond (info site .void) (testNonempty site) (skipAssert site) (failAssert site))

def localRef : Param := ⟨"d9",.int,true⟩

def fetch : Expr :=
  .call (info "688:29" .int .lvalue) frontRefName [address "688:29"]

def bindRef : Stmt := .seq [.decl localRef fetch]

def shift : Stmt := .eval (.call (info "689:9" .void) incrementFrontName [address "689:9"])

def popper : Expr :=
  .unary (info "694:16" (.ptr (.record popperName))) "&" false
    (.cast (info "694:16" (.record popperName) .lvalue) "NoOp"
      (field "694:16" popperId (.record popperName)))

def popCall : Expr :=
  .call (info "694:16" .int) popperCallName [popper,.var (info "694:26" .int .lvalue) "d9"]

def popFront : Func :=
  ⟨popFrontName,[⟨"this",.ptr (.record ringName),false⟩],.int,
    .seq [.block [assertNonempty "686:9",bindRef,shift,.ret (some popCall)]],false⟩

theorem popFront_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == popFrontName) = some popFront := link.function rfl

end Source
namespace Pop
open Source

variable {p : Program} {s : Site} {m : Memory} {q : Buffer Int} {b c : Block} {x : Int}
  {k : Code} {vs : Stack}

def localMemAt (s : Site) (m : Memory) (n : Nat) := nested s.loc .none m n

theorem assert_nonempty (link : Header.Linked library p)
    (r : Readable s m q b) (positive : 0 < q.count)
    (phase : Object.Ordinary k) (space : m.blocks.size + 2 ≤ 2^31) (site : String) :
    To p (.live (.exec (assertNonempty site) :: k) vs (localMemAt s m 0))
      (.live k vs (localMemAt s m 1)) := by
  let i := info site .bool
  let cond := Expr.cond (info site .void) (testNonempty site) (skipAssert site) (failAssert site)
  let select := Instr.choose (info site .void) [.eval (skipAssert site)] [.eval (failAssert site)]
  let test := Expr.call i emptyName [constAddress site]
  let tail := Instr.unary i "!" false :: .cast i "NoOp" :: select :: .drop :: k
  let mid := localMemAt s m 0
  let out := localMemAt s m 1
  have inside : Readable s mid q b := r.inside
  have room : mid.blocks.size + 1 ≤ 2^31 := by
    simpa [mid,localMemAt,nested,Memory.enter,Method.padded_size,Method.frame_size,Method.Arg.cost]
      using space
  refine To.step (u := .live (.eval cond :: .drop :: k) vs mid) rfl rfl ?_
  refine To.step (u := .live (.eval (testNonempty site) :: select :: .drop :: k) vs mid) rfl rfl ?_
  refine To.step (u := .live (.eval (.unary i "!" false test) ::
    .cast i "NoOp" :: select :: .drop :: k) vs mid) rfl rfl ?_
  refine To.step (u := .live (.eval test :: tail) vs mid) rfl rfl ?_
  refine Arguments.call1.trans ?_
  refine (r.receiver.constAddress (arg := .none) (n := 0) r.direct trivial site _ _).trans ?_
  refine (empty link inside.receiver inside.size _ [0] (.ptr s.loc :: vs) vs tail rfl
    (fun m v => phase m v) room).trans ?_
  have nonzero : ((q.count : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [nonzero]
  refine To.step (u := .live (.cast i "NoOp" :: select :: .drop :: k) (boolean true :: vs) out)
    rfl rfl ?_
  refine To.step (u := .live (select :: .drop :: k) (boolean true :: vs) out) rfl rfl ?_
  refine (To.choose (b := true) rfl).trans ?_
  refine To.step (u := .live (.eval (.lit (info site .int) 0) ::
    .cast (info site .void) "ToVoid" :: .drop :: k) vs out) rfl rfl ?_
  refine To.step (u := .live (.cast (info site .void) "ToVoid" :: .drop :: k)
    (literal (info site .int) 0 :: vs) out) rfl rfl ?_
  refine To.step (u := .live (.drop :: k) (.unit :: vs) out) rfl rfl ?_
  exact Segment.one rfl rfl

def head (s : Site) (q : Buffer Int) := advance s.base q.head

def withRef (d : Addr) (mem : Memory) : Memory :=
  {mem with scopes := {names := [("d9",d)]} :: mem.scopes.drop 1}

def active (s : Site) (q : Buffer Int) (m : Memory) (n : Nat) :=
  withRef (head s q) (localMemAt s m n)

theorem bind_ref (link : Header.Linked library p)
    (r : Readable s m q b) (bound : q.head < q.capacity)
    (cell : Slot m (head s q) c s.gen .int .live (.num x))
    (phase : Object.Ordinary k) (space : m.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec bindRef :: k) vs (localMemAt s m 1))
      (.live k vs (active s q m 2)) := by
  let mid := localMemAt s m 1
  let out := localMemAt s m 2
  have inside : Readable s mid q b := r.inside
  have room : mid.blocks.size + 1 ≤ 2^31 := by
    simpa [mid,localMemAt,nested,Memory.enter,Method.padded_size,Method.frame_size,Method.Arg.cost]
      using space
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval fetch :: .bind fetch.info localRef :: k) vs mid) rfl rfl ?_
  refine Arguments.call1.trans ?_
  refine (inside.receiver.address inside.direct "688:29"
    (r.receiver.selfAt (arg := .none) (n := 1) trivial _) _ _).trans ?_
  have path := front_ref link inside.receiver inside.data inside.index inside.range bound
    (Method.slot_pad (Method.slot cell)) (info "688:29" .int .lvalue) [0] (.ptr s.loc :: vs) vs
    (.bind fetch.info localRef :: k) rfl (fun m v => phase m v) room
  unfold mid localMemAt nested at path
  rw [Method.padded_add] at path
  refine path.trans (Segment.one ?_ rfl)
  change [declare fetch.info localRef k (.loc (head s q) :: vs) out] = _
  have good : Slot out (head s q) c s.gen .int .live (.num x) := Method.slot_pad (Method.slot cell)
  have bound : out.bind "d9" true (.loc (head s q)) = .ok (active s q m 2) := by
    simp [Memory.bind,good.element,Bind.bind,Except.bind]
    rfl
  simp [declare,checked,pop,bindParam,localRef,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Pop
end Theseus.Library.Ring
