import OwnerPublic
import OwnerDestroy
import Theseus.Library.Comparison
import Theseus.Library.Unique.Calls
import Theseus.Logic.PointerTest
import Theseus.Logic.ManyRules

/-! A direct, noexcept OwnerCell::transfer_to call. The parameter and
    field identifiers vary with include order. Check the whole imported
    definition, including its guard order and its actual write order. -/
namespace Owner.Move
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework (select field)

def selected := cpp_select% (select Pair.b_declarations (.method "OwnerCell" "transfer_to")
  (some "bool (OwnerCell &) noexcept"))
def cls := OwnerDestroy.dropB.owner

structure Ids where
  field : String
  arg : String

namespace Ids
def info (pos : String) (t := Ty.ptr .int) (cat := Cat.prvalue) : Info :=
  ⟨t,cat,"examples/deterministic/b/owner.hpp:" ++ pos⟩
def self (pos : String) := Expr.cast (info pos (.ptr (.record cls))) "LValueToRValue"
  (.var (info pos (.ptr (.record cls)) .lvalue) "this")
def null (pos : String) := Expr.cast (info pos) "NullToPointer" (.lit (info pos (.ptr .void)) 0)
def no := Expr.lit (info "17:14" .bool) 0
def yes := Expr.lit (info "20:12" .bool) 1

variable (a : Ids)
def ref (pos : String) := Expr.var (info pos (.record cls) .lvalue) a.arg
def dst (pos : String) := Expr.member (info pos (.ptr .int) .lvalue) (a.ref pos) a.field
def src (pos : String) := Expr.member (info pos (.ptr .int) .lvalue)
  (.unary (info pos (.record cls) .lvalue) "*" false (self pos)) a.field
def read (pos : String) := Expr.cast (info pos) "LValueToRValue" (a.src pos)
def same := Expr.binary (info "16:9" .bool) "==" (self "16:9")
  (.unary (info "16:17" (.ptr (.record cls))) "&" false (a.ref "16:18"))
def occupied := Expr.binary (info "16:33" .bool) "!="
  (.cast (info "16:33") "LValueToRValue" (a.dst "16:33")) (null "16:52")
def empty := Expr.binary (info "16:63" .bool) "==" (a.read "16:63") (null "16:70")
def test := Expr.binary (info "16:9" .bool) "||"
  (.binary (info "16:9" .bool) "||" a.same a.occupied) a.empty
def assign := Stmt.eval (.binary (info "18:5" (.ptr .int) .lvalue) "="
  (a.dst "18:5") (a.read "18:23"))
def clear := Stmt.eval (.binary (info "19:5" (.ptr .int) .lvalue) "="
  (a.src "19:5") (null "19:11"))
def steps := [Stmt.branch a.test (.block [.ret (some no)]) .skip,
  a.assign,a.clear,.ret (some yes)]
def fn : Func :=
  ⟨selected.key,[⟨"this",.ptr (.record cls),false⟩,⟨a.arg,.record cls,true⟩],.bool,
    .seq [.block a.steps],true⟩
def layout : Record :=
  { name := cls,fields := [⟨a.field,.ptr .int,false⟩], dtor := some OwnerDestroy.dropB.call.key}
def param (d : Unique.Site) := Method.Arg.record a.arg cls d.loc
abbrev frame (m : Memory) (s d : Unique.Site) := Method.body cls s.loc (a.param d) m
end Ids

structure Bound (a : Ids) (p : Program) : Prop where
  distinct : a.arg ≠ "this"
  layout : p.records.filter (·.name == cls) = [a.layout]
  source : p.funcs.filter (·.name == selected.key) = [a.fn]
  runtime : p.constantFns.contains selected.key = false

def localIds : Ids := ⟨OwnerDestroy.ptrB.field.id,"d2"⟩
theorem original : Bound localIds Pair.b := ⟨by decide,rfl,rfl,rfl⟩

theorem actual :
    Pair.b.funcs[3]? = some selected.fn ∧ selected.fn = localIds.fn ∧
    OwnerDestroy.ptrB.layout.record = localIds.layout ∧
    (Framework.Occurrence.Node.stmt selected.fn.body).atPath [0,0,0] = some (.expr localIds.test) ∧
    (Framework.Occurrence.Node.stmt selected.fn.body).atPath [0,1] = some (.stmt localIds.assign) ∧
    (Framework.Occurrence.Node.stmt selected.fn.body).atPath [0,2] = some (.stmt localIds.clear) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def site (f : String) (s : Unique.Site) : OneField.Site := ⟨cls,s.id,f,s.root,s.member⟩

structure Support (f : String) (m : Memory) (s : Unique.Site) (q : Unique.Point) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some ((site f s).header .live))
  member : ∃ v, m.blocks[s.member]? = some (some (s.block v))
  target : Unique.Target m q

structure Ready (f : String) (m : Memory) (s : Unique.Site) (q : Unique.Point) : Prop where
  support : Support f m s q
  slot : Slot m s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q)

variable {p : Program} {a : Ids} {f : String} {m out : Memory} {s d : Unique.Site}
  {q r : Unique.Point} {i : Info} {k : Code} {stack vs : Stack} {order : List Nat}
  {n j : Nat}

theorem Support.bound (h : Support f m s q) : s.member < m.blocks.size := by
  obtain ⟨_,v⟩ := h.member
  exact (Array.getElem?_eq_some_iff.mp v).choose

theorem Support.outside (h : Support f m s q) (t : Unique.Target m (some j)) :
    ¬s.ownsBlock j := by
  obtain ⟨_,asset,_⟩ := t
  obtain ⟨_,slot⟩ := h.member
  rintro (rfl|rfl)
  · cases Option.some.inj (Option.some.inj (h.header.symm.trans asset.present))
    cases asset.storage
  · cases Option.some.inj (Option.some.inj (slot.symm.trans asset.present))
    cases asset.storage

theorem Support.disjoint (h : Support f m s q) (l : Support f m d r)
    (ne : s.root ≠ d.root) (x : s.ownsBlock j) (y : d.ownsBlock j) : False := by
  obtain ⟨_,left⟩ := h.member
  obtain ⟨_,right⟩ := l.member
  rcases x with rfl|rfl <;> rcases y with eq|eq
  · exact ne eq
  · rw [← eq,h.header] at right
    cases Option.some.inj (Option.some.inj right)
  · rw [eq,l.header] at left
    cases Option.some.inj (Option.some.inj left)
  · rw [eq,right] at left
    exact ne (congrArg Prod.fst (Option.some.inj
      (congrArg Block.position (Option.some.inj (Option.some.inj left.symm)))))

theorem Ready.direct (h : Ready f m s q) :
    Method.Direct m s.loc ((site f s).header .live) cls :=
  ⟨h.support.nz,h.support.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.slot.runtime⟩

theorem Bound.lookup (h : Bound a p) : p.funcs.find? (·.name == selected.key) = some a.fn := by
  rw [← List.head?_filter,h.source]
  rfl

private theorem rootEq {t : Ty} (x : Root m n t) (y : Root m j t) :
    binaryOp m .bool "==" (.ptr ⟨n,0⟩) (.ptr ⟨j,0⟩) = .ok (m,boolean (n == j)) := by
  obtain ⟨_,left,lp,ld,lt,lx⟩ := x.storage
  obtain ⟨_,right,rp,rd,rt,ly⟩ := y.storage
  by_cases eq : n = j
  · subst j
    simp [binaryOp,show isAssign "==" = false from rfl,binaryValue,Memory.relative_self,
      comparison,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have relative := m.relative_roots eq left right lp rp ld rd lt rt
  have fixed : m.uncertainBaseLayout ⟨n,0⟩ ⟨j,0⟩ = false := by
    simp [Memory.uncertainBaseLayout,left,right,Ne.symm (Nat.ne_of_gt lx),Ne.symm (Nat.ne_of_gt ly)]
  simp [binaryOp,show isAssign "==" = false from rfl,binaryValue,relative,fixed,
    beq_eq_false_iff_ne.mpr eq,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem evalSame (bound : Bound a p) (src : Ready a.field m s q) (dst : Ready a.field m d r) :
    Eval p a.same (a.frame m s d) (boolean (s.root == d.root)) (a.frame m s d) := by
  have x : Root (a.frame m s d) s.root (.record cls) :=
    ⟨_,src.direct.inside.present,rfl,rfl,rfl,Nat.zero_lt_one⟩
  have y : Root (a.frame m s d) d.root (.record cls) :=
    ⟨_,(Method.prior (Nat.lt_trans dst.support.before dst.support.bound)).trans dst.support.header,
      rfl,rfl,rfl,Nat.zero_lt_one⟩
  have nz := Nat.ne_of_gt (Nat.zero_lt_of_lt src.support.bound)
  obtain ⟨_,lookup,load⟩ := Method.receiver (m := m) (cls := cls) (a := s.loc)
    (arg := a.param d) bound.distinct nz
  have direct := dst.direct.transport (out := a.frame m s d)
    (Method.prior (Nat.lt_trans dst.support.before dst.support.bound))
    (Method.runtime src.slot.runtime)
  exact Eval.pointer_compare (fun _ _ => rfl)
    (Eval.cast (Eval.var lookup) (by decide) load)
    (Object.addressOf (Eval.var Method.record) direct.address)
    (x.specified y) (y.specified x) (rootEq x y)

private theorem lhs (dst : Ready a.field m d r) (pos : String) :
    Eval p (a.dst pos) (a.frame m s d) (.loc d.field) (a.frame m s d) := by
  have direct := dst.direct.transport (out := a.frame m s d)
    (Method.prior (Nat.lt_trans dst.support.before dst.support.bound))
    (Method.runtime dst.slot.runtime)
  exact Eval.member (Eval.var Method.record)
    (direct.member (f := ⟨a.field,false,some d.field,0⟩)
      (by simp [site,OneField.Site.header]; rfl) rfl)

private theorem rhs (bound : Bound a p) (src : Ready a.field m s q) (pos : String) :
    Eval p (a.src pos) (a.frame m s d) (.loc s.field) (a.frame m s d) :=
  Eval.member (src.direct.self bound.distinct)
    (src.direct.inside.member (f := ⟨a.field,false,some s.field,0⟩)
      (by simp [site,OneField.Site.header]; rfl) rfl)

private theorem read (bound : Bound a p) (src : Ready a.field m s q) (pos : String) :
    Eval p (a.read pos) (a.frame m s d) (Unique.ptr q) (a.frame m s d) :=
  eval_read (rhs bound src pos) (Method.slot src.slot) (Unique.ptr_readable q)

private theorem null (pos : String) : Eval p (Ids.null pos) m (.ptr .null) m :=
  Eval.cast Eval.lit (by decide) rfl

private theorem guarded (h : m.blocks[0]? = some none) :
    (a.frame m s d).blocks[0]? = some none :=
  (Method.prior (Array.getElem?_eq_some_iff.mp h).choose).trans h

private theorem point (t : Unique.Target m q) :
    ∃ n, Unique.ptr q = .ptr ⟨n,0⟩ ∧ (n == 0) = q.isNone ∧ (n != 0) = q.isSome := by
  cases q with
  | none => exact ⟨0,rfl,rfl,rfl⟩
  | some j =>
    obtain ⟨_,a,_⟩ := t
    exact ⟨j,rfl,beq_eq_false_iff_ne.mpr a.nz,bne_iff_ne.mpr a.nz⟩

private theorem occupied (dst : Ready a.field m d r) (zero : m.blocks[0]? = some none) :
    Eval p a.occupied (a.frame m s d) (boolean r.isSome) (a.frame m s d) := by
  have value := eval_read (i := Ids.info "16:33") (lhs (a := a) (p := p) (s := s) dst "16:33")
    (Method.slot dst.slot) (Unique.ptr_readable r)
  obtain ⟨n,ptr,_,test⟩ := point dst.support.target
  rw [ptr] at value
  rw [← test]
  exact Eval.null_ne (guarded zero) rfl (fun _ _ => rfl) value (null "16:52")

private theorem empty (bound : Bound a p) (src : Ready a.field m s q) (zero : m.blocks[0]? = some none) :
    Eval p a.empty (a.frame m s d) (boolean q.isNone) (a.frame m s d) := by
  have value := read (d := d) bound src "16:63"
  obtain ⟨n,ptr,test,_⟩ := point src.support.target
  rw [ptr] at value
  rw [← test]
  exact Eval.null_eq (guarded zero) rfl (fun _ _ => rfl) value (null "16:70")

private theorem stop {l r : Expr} (left : Eval p l m (boolean true) m) :
    Eval p (.binary i "||" l r) m (boolean true) m := by
  intro k vs
  refine To.step (u := .live (.eval l :: .choose i [.push (.num 1)] [.eval r] :: k) vs m)
    rfl rfl ?_
  exact (left _ _).trans (To.step rfl rfl (Segment.one rfl rfl))

private theorem next {l r : Expr} {b : Bool} (left : Eval p l m (boolean false) m)
    (right : Eval p r m (boolean b) m) : Eval p (.binary i "||" l r) m (boolean b) m := by
  intro k vs
  refine To.step (u := .live (.eval l :: .choose i [.push (.num 1)] [.eval r] :: k) vs m)
    rfl rfl ?_
  exact (left _ _).trans (To.step rfl rfl (right k vs))

theorem selfTest (bound : Bound a p) (src : Ready a.field m s q) :
    Eval p a.test (a.frame m s s) (boolean true) (a.frame m s s) := by
  have hit := evalSame bound src src
  rw [beq_self_eq_true] at hit
  exact stop (stop hit)

theorem guard (bound : Bound a p) (src : Ready a.field m s q) (dst : Ready a.field m d r)
    (ne : s.root ≠ d.root) (zero : m.blocks[0]? = some none) :
    Eval p a.test (a.frame m s d) (boolean (r.isSome || q.isNone)) (a.frame m s d) := by
  have separate := evalSame bound src dst
  rw [beq_eq_false_iff_ne.mpr ne] at separate
  have busy := occupied (p := p) (s := s) (a := a) dst zero
  cases r with
  | none => exact next (next separate busy) (empty bound src zero)
  | some j => exact stop (next separate busy)

def returns (k : Code) : Code := .leave :: .endCall selected.key .bool :: .barrier :: k

def rest (a : Ids) (k : Code) : Code :=
  .exec a.assign :: .exec a.clear :: .exec (.ret (some Ids.yes)) :: returns k

private theorem start (bound : Bound a p) (src : Ready a.field m s q) (dst : Ready a.field m d r)
    (args : gather order stack = ([.ptr s.loc,.loc d.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i selected.key order :: k) stack m)
      (.live (.eval a.test :: .choose a.test.info [.exec (.block [.ret (some Ids.no)])]
        [.exec .skip] :: rest a k) vs (a.frame m s d)) := by
  refine (Method.enter_checked (arg := a.param d) rfl bound.lookup (ordinary _ _) src.slot.runtime
    room ⟨_,dst.direct.element⟩ src.direct.mostDerived (src.direct.checkCall (.inl rfl))
    src.direct.recordName args).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (Segment.one rfl rfl))

private theorem finish {v : Value} :
    To p (.live (.jump .ret :: returns k) (v :: vs) (a.frame m s d))
      (.live k (v :: vs) (Method.padded m 1)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.frame cls s.loc (a.param d) m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

theorem refuse (bound : Bound a p) (src : Ready a.field m s q) (dst : Ready a.field m d r)
    (test : Eval p a.test (a.frame m s d) (boolean true) (a.frame m s d))
    (args : gather order stack = ([.ptr s.loc,.loc d.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i selected.key order :: k) stack m)
      (.live k (boolean false :: vs) (Method.padded m 1)) := by
  refine (start bound src dst args ordinary room).trans ((test _ _).trans ?_)
  refine To.step rfl rfl (Arguments.block.trans ?_)
  refine (Arguments.ret Eval.lit).trans ((Arguments.jumpScope rfl).trans ?_)
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall selected.key .bool ::
    .barrier :: k) (boolean false :: vs) (a.frame m s d)) rfl rfl ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (boolean false :: vs)
    (Method.frame cls s.loc (a.param d) m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

theorem Support.keep (h : Support f m s q) (same : ∀ j, j < m.blocks.size →
    s.ownsBlock j ∨ q = some j → out.blocks[j]? = m.blocks[j]?) : Support f out s q := by
  obtain ⟨v,hv⟩ := h.member
  exact ⟨h.nz,h.before,(same _ (Nat.lt_trans h.before h.bound) (.inl (.inl rfl))).trans h.header,
    ⟨v,(same _ h.bound (.inl (.inr rfl))).trans hv⟩,
    h.target.transport (fun _ eq lt => same _ lt (.inr eq))⟩

theorem Ready.frame (src : Ready f m s q) (dst : Ready f m d r) (ne : s.root ≠ d.root)
    (v : Unique.Point) : Ready f (Unique.set m d r v) s q := by
  have keep : ∀ j, j < m.blocks.size → s.ownsBlock j ∨ q = some j →
      (Unique.set m d r v).blocks[j]? = m.blocks[j]? := by
    intro j _ touched
    have apart : d.member ≠ j := by
      intro eq
      rcases touched with owner|rfl
      · exact src.support.disjoint dst.support ne owner (.inr eq.symm)
      · exact dst.support.outside src.support.target (.inr eq.symm)
    simp [Unique.set,put,Unique.Site.field,apart]
  exact ⟨src.support.keep keep,src.slot.transport
    (keep _ src.support.bound (.inl (.inr rfl))) src.slot.runtime⟩

theorem Ready.update (src : Ready f m s q) (target : Unique.Target m r) :
    Ready f (Unique.set m s q r) s r := by
  have fresh : Slot (Unique.set m s q r) s.field (s.image r) 0 (.ptr .int) .live (Unique.ptr r) :=
    src.slot.after (Unique.ptr_shape r)
  refine ⟨⟨src.support.nz,src.support.before,?_,⟨_,fresh.present⟩,target.transport ?_⟩,fresh⟩
  · simp [Unique.set,put,Unique.Site.field,Ne.symm (Nat.ne_of_lt src.support.before),
      src.support.header]
  · rintro j rfl _
    have ne : s.member ≠ j := fun eq => src.support.outside target (.inr eq.symm)
    simp [Unique.set,put,Unique.Site.field,ne]

theorem Ready.pad (src : Ready f m s q) : Ready f (Method.padded m 1) s q :=
  ⟨src.support.keep (fun _ lt _ => Object.holes_at lt 1),
    src.slot.transport (Object.holes_at src.support.bound 1) src.slot.runtime⟩

def result (m : Memory) (s d : Unique.Site) (q : Unique.Point) :=
  Method.padded (Unique.set (Unique.set m d none q) s q none) 1

theorem changed (src : Ready f m s q) (dst : Ready f m d none) (ne : s.root ≠ d.root) :
    Ready f (result m s d q) s none ∧ Ready f (result m s d q) d q ∧
    Changes m (result m s d q) 1 (fun j => j = s.member ∨ j = d.member) := by
  have source := src.frame dst ne q
  have dest := dst.update src.support.target
  let writes := fun j => j = s.member ∨ j = d.member
  exact ⟨(source.update (r := none) trivial).pad,(dest.frame source (Ne.symm ne) none).pad,
    (Changes.write (W := writes) dst.slot (Unique.ptr q) (.inr rfl)).trans
      ((Changes.write (W := writes) source.slot (Unique.ptr none) (.inl rfl)).trans (Changes.holes _ _ _))⟩

theorem writeDestination (bound : Bound a p) (src : Ready a.field m s q)
    (dst : Ready a.field m d none) :
    Exec p a.assign (a.frame m s d) (a.frame (Unique.set m d none q) s d) := by
  unfold Unique.set Ids.frame
  rw [← Method.put_body dst.slot]
  exact Exec.discard (eval_assign (read bound src "18:23")
    (lhs dst "18:5") (Method.slot dst.slot))

theorem clearSource (bound : Bound a p) (src : Ready a.field m s q) :
    Exec p a.clear (a.frame m s d) (a.frame (Unique.set m s q none) s d) := by
  unfold Unique.set Ids.frame
  rw [← Method.put_body src.slot]
  exact Exec.discard (eval_assign (null "19:11")
    (rhs bound src "19:5") (Method.slot src.slot))

theorem move (bound : Bound a p) (src : Ready a.field m s (some j))
    (dst : Ready a.field m d none) (ne : s.root ≠ d.root) (zero : m.blocks[0]? = some none)
    (args : gather order stack = ([.ptr s.loc,.loc d.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i selected.key order :: k) stack m)
      (.live k (boolean true :: vs) (result m s d (some j))) := by
  refine (start bound src dst args ordinary room).trans ((guard bound src dst ne zero _ _).trans ?_)
  refine To.step rfl rfl ((Exec.skip _ _).trans ?_)
  refine (writeDestination bound src dst _ _).trans ?_
  refine (clearSource bound (src.frame dst ne (some j)) _ _).trans ?_
  exact (Arguments.ret Eval.lit).trans finish

noncomputable section
open Iris Iris.BI
open OwnerDestroy (resources)
local bi (IProp CppGF)

variable {γ : GName} {x y : Unique.Holding}

theorem borrow (γ : GName) (s : Unique.Site) (j : Nat) (x : Int) :
    tickets γ (resources s (some (j,x))) ⊢ integer γ ⟨j,0⟩ 0 x ∗
      ∀ y : Int, integer γ ⟨j,0⟩ 0 y -∗ tickets γ (resources s (some (j,y))) := by
  simp only [resources,Unique.targetOf,Option.map_some]
  iintro H
  ihave ⟨R,A⟩ := (tickets.append _ _).1 $$ H
  ihave X := Unique.payload.asset.1 $$ A
  ihave ⟨X,K⟩ := Unique.asset.borrow $$ X
  iframe X
  iintro %y Y
  ihave B := K $$ %y Y
  ihave T := Unique.payload.asset.2 $$ B
  iapply (tickets.append _ _).2 $$ [$R $T]

def view (f : String) : View :=
  ⟨Support f,fun γ s x => tickets γ (resources s x),borrow⟩

theorem Support.read (h : Support f m s (Unique.targetOf x)) :
    heap γ m ∗ tickets γ (resources s x) ⊢ ⌜Ready f m s (Unique.targetOf x)⌝ := by
  simp only [resources,OwnerDestroy.record,List.cons_append,List.nil_append,tickets]
  iintro ⟨W,-,-,X,-⟩
  have ok : heap γ m ∗ ticket γ (cellKey s.field)
      (.cell 0 OwnerDestroy.ptrB.field.ty .live (Unique.ptr (Unique.targetOf x))) ⊢
      ⌜∃ b, Slot m s.field b 0 (.ptr .int) .live (Unique.ptr (Unique.targetOf x))⌝ :=
    Indexed.agreement
  ihave %slot := ok $$ [$W $X]
  ipureintro
  obtain ⟨b,hb⟩ := slot
  obtain ⟨v,hv⟩ := h.member
  cases Option.some.inj (Option.some.inj (hb.present.symm.trans hv))
  have stored : v = Unique.ptr (Unique.targetOf x) := hb.stored
  subst v
  exact ⟨h,hb⟩

theorem padding (rt : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 1) := by
  refine heap.transport ?_ rt
  intro j _ hb
  exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb

theorem update (src : Ready f m s (Unique.targetOf x)) (dst : Ready f m d none)
    (ne : s.root ≠ d.root) :
    heap γ m ∗ tickets γ (resources s x) ∗ tickets γ (resources d none) ⊢ |==>
      (heap γ (result m s d (Unique.targetOf x)) ∗
        tickets γ (resources s none) ∗ tickets γ (resources d x)) := by
  let q := Unique.targetOf x
  let mid := Unique.set m d none q
  have first := Indexed.write (γ := γ) dst.slot (Unique.ptr_shape q)
  have second := Indexed.write (γ := γ) (src.frame dst ne q).slot (Unique.ptr_shape none)
  simp only [cell,Unique.set,q] at first second
  simp only [resources,OwnerDestroy.record,List.cons_append,List.nil_append,tickets,
    OwnerDestroy.layoutB.2.1,show Unique.targetOf none = none from rfl]
  iintro ⟨W,⟨S,U,X,A⟩,D,V,Y,B⟩
  imod first $$ [$W $Y] with ⟨W,Y⟩
  imod second $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe S U X B D V Y A
  have pad := padding (γ := γ) (m := Unique.set mid s q none) src.slot.runtime
  simp only [result,mid,Unique.set,q] at pad ⊢
  iapply pad $$ W

theorem selfRule (bound : Bound a p) : Self p selected.key (view a.field) := by
  intro γ m s x k vs sup ordinary room i order stack args
  change Support a.field m s (Unique.targetOf x) at sup
  dsimp only [view]
  apply Rule.inspect sup.read
  intro src
  refine Rule.lift (out := Method.padded m 1) (exit := .value (boolean false))
    (refuse bound src src (selfTest bound src) args ordinary room) ?_
  dsimp only [kept,view]
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply padding src.slot.runtime $$ W
  ipureintro
  exact ⟨rfl,rfl,rfl,src.pad.support,Changes.holes _ _ _⟩

theorem transferRule (bound : Bound a p) : Transfer p selected.key (view a.field) := by
  intro γ m s d x y k vs ne sup support zero ordinary room i order stack args
  change Support a.field m s (Unique.targetOf x) at sup
  change Support a.field m d (Unique.targetOf y) at support
  have inspect : heap γ m ∗ (tickets γ (resources s x) ∗ tickets γ (resources d y)) ⊢
      ⌜Ready a.field m s (Unique.targetOf x) ∧ Ready a.field m d (Unique.targetOf y)⌝ := by
    iintro ⟨W,X,Y⟩
    ihave %src := sup.read $$ [$W $X]
    ihave %dst := support.read $$ [$W $Y]
    ipureintro
    exact ⟨src,dst⟩
  dsimp only [view]
  apply Rule.inspect inspect
  rintro ⟨src,dst⟩
  cases ok : moves x y with
  | false =>
    have test := guard bound src dst ne zero
    have hold : ((Unique.targetOf y).isSome || (Unique.targetOf x).isNone) = true := by
      cases x <;> cases y <;> first | rfl | contradiction
    rw [hold] at test
    refine Rule.lift (out := Method.padded m 1) (exit := .value (boolean false))
      (refuse bound src dst test args ordinary room) ?_
    simp only [moved,source,destination,ok,Bool.false_eq_true,↓reduceIte]
    iintro ⟨W,X,Y⟩
    imodintro
    iframe X Y
    isplitl [W]
    · iapply padding src.slot.runtime $$ W
    ipureintro
    exact ⟨trivial,trivial,src.pad.support,dst.pad.support,Changes.holes _ _ _⟩
  | true =>
    cases x with
    | none => contradiction
    | some pair =>
      obtain ⟨j,x⟩ := pair
      cases y with
      | some _ => contradiction
      | none =>
        change Ready a.field m s (some j) at src
        change Ready a.field m d none at dst
        obtain ⟨left,right,effect⟩ := changed src dst ne
        refine Rule.lift (out := result m s d (Unique.targetOf (some (j,x)))) (exit := .value (boolean true))
          (move bound src dst ne zero args ordinary room) ?_
        simp only [moved,source,destination,ok,↓reduceIte]
        iintro H
        imod update (x := some (j,x)) src dst ne $$ H with ⟨W,X,Y⟩
        imodintro
        iframe W X Y
        ipureintro
        exact ⟨trivial,trivial,left.support,right.support,by simpa [Unique.targetOf] using effect⟩

theorem transferB : Transfer Pair.b selected.key (view localIds.field) := transferRule original
theorem selfB : Self Pair.b selected.key (view localIds.field) := selfRule original

#print axioms actual
#print axioms original
#print axioms selfTest
#print axioms guard
#print axioms refuse
#print axioms move
#print axioms changed
#print axioms update
#print axioms borrow
#print axioms transferB
#print axioms selfB

end
end Owner.Move
