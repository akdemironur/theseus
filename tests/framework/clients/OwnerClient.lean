import OwnerPublic
import Theseus.Library.Unique.Check

/-! Client reasoning imports only the contract and public caller rules.
    Actual declaration keys, local IDs and statement positions are
    supplied separately at the link. -/
noncomputable section
namespace Owner.Client
open Theseus Theseus.Logic Theseus.Library Theseus.Logic.Indexed Iris Iris.BI
open Unique.Caller (info null)
local bi (IProp CppGF)

/-- The client requires the identity and address of its local handles
    to survive changes outside each handle and its current pointee. -/
structure Laws (V : View) : Prop where
  address : ∀ {m s q}, V.supports m s q → m.address (.loc s.loc) = .ok (.ptr s.loc)
  target : ∀ {m s q}, V.supports m s q → Unique.Target m q
  frame : ∀ {m out : Memory} {s q}, V.supports m s q →
    (∀ j, j < m.blocks.size → s.ownsBlock j ∨ q = some j → out.blocks[j]? = m.blocks[j]?) →
    V.supports out s q

structure Ops (p : Program) (a : Names) (V : View) : Prop extends Laws V where
  send : Transfer p a.transfer V
  read : Get p a.get V

variable {p : Program} {V : View} {a : Names} {m out : Memory} {s d : Unique.Site}
  {q : Unique.Point} {γ : GName} {k : Code} {vs : Stack} {x y : Unique.Holding}
  {j : Nat} {n : Int} {pos call : String} {reject : Stmt}

def ty := Ty.record "OwnerCell"
def lvalue (id pos : String) := Expr.var (info ty pos .lvalue) id
def receiver (id pos : String) (readOnly : Bool) :=
  Expr.unary (info (.ptr ty) pos) "&" false
    (if readOnly then .cast (info ty pos .lvalue) "NoOp" (lvalue id pos) else lvalue id pos)
def localAt (m : Memory) (s : Unique.Site) := m.lookup s.id = .ok (.loc s.loc)

theorem localAt.after (h : localAt m s) (same : out.scopes = m.scopes) : localAt out s := by
  simpa only [localAt,Memory.lookup,same] using h

theorem recv (laws : Laws V) (h : V.supports m s q) (localName : localAt m s)
    (readOnly : Bool) : Eval p (receiver s.id pos readOnly) m (.ptr s.loc) m := by
  apply Object.addressOf _ (laws.address h)
  cases readOnly with
  | false => exact Eval.var localName
  | true => exact Eval.cast (Eval.var localName) (by decide) rfl

structure Test where
  yes : Bool
  pos : String
  call : String
  arg : String
  fail : Stmt

namespace Test
variable (t : Test) (a : Names) (l r : String) (k : Code)
def send := Expr.call (info .bool t.call) a.transfer
  [receiver l t.call false,lvalue r t.arg]
def cond := if t.yes then Expr.unary (info .bool t.pos) "!" false (t.send a l r)
  else t.send a l r
def stmt := Stmt.branch (t.cond a l r) t.fail .skip
def choose := Instr.choose (t.cond a l r).info [.exec t.fail] [.exec .skip] :: k
def suffix := if t.yes then Instr.unary (info .bool t.pos) "!" false :: t.choose a l r k
  else t.choose a l r k

theorem enter :
    To p (.live (.exec (t.stmt a l r) :: k) vs m)
      (.live (.eval (t.send a l r) :: t.suffix a l r k) vs m) := by
  refine To.step (u := .live (.eval (t.cond a l r) :: t.choose a l r k) vs m) rfl rfl ?_
  unfold cond suffix
  split
  · exact Segment.one rfl rfl
  · exact .refl

theorem pass :
    To p (.live (t.suffix a l r k) (boolean t.yes :: vs) m) (.live k vs m) := by
  have done : To p (.live (t.choose a l r k) (.num 0 :: vs) m) (.live k vs m) :=
    To.step rfl rfl (Exec.skip k vs)
  unfold suffix
  split
  · rename_i eq
    rw [eq]
    exact To.step rfl rfl done
  · rename_i no
    rw [Bool.eq_false_iff.mpr no]
    exact done
end Test

def sent (V : View) (γ : GName) (m : Memory) (s d : Unique.Site) (x y : Unique.Holding) :
    Ensures :=
  fun e out w => iprop(⌜e = .fall ∧ w = [] ∧
    V.supports out s (Unique.targetOf (source x y)) ∧
    V.supports out d (Unique.targetOf (destination x y)) ∧
    Changes m out 1 (fun j => moves x y = true ∧ (j = s.member ∨ j = d.member))⌝ ∗
    V.own γ s (source x y) ∗ V.own γ d (destination x y))

theorem send (ops : Ops p a V) (t : Test) (ok : moves x y = t.yes)
    (ne : s.root ≠ d.root) (left : localAt m s) (right : localAt m d)
    (src : V.supports m s (Unique.targetOf x)) (dst : V.supports m d (Unique.targetOf y))
    (zero : m.blocks[0]? = some none) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ p (.live (.exec (t.stmt a s.id d.id) :: k) vs m)
      m iprop(V.own γ s x ∗ V.own γ d y) k vs (sent V γ m s d x y) := by
  intro hist post frame next
  apply To.wp (t.enter a s.id d.id k)
  have plain : Object.Ordinary (t.suffix a s.id d.id k) := by
    unfold Test.suffix
    split <;> exact ordinary
  refine ((ops.send γ m s d x y _ vs ne src dst zero plain room).unary
    (i := info .bool t.call) (recv (pos := t.call) ops.toLaws src left false)
    (Eval.var (i := info ty t.arg .lvalue) right)) hist post frame ?_
  intro e out ev
  unfold moved
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,l,r,step⟩ := facts
  have done := next .fall out []
  simp only [resume,sent,List.append_nil] at done
  simp only [resume,ok,List.append_nil]
  iapply (t.pass a s.id d.id k).wp done
  iframe W H F
  ipureintro
  exact ⟨trivial,trivial,l,r,step⟩

def get (a : Names) (id pos : String) :=
  Expr.call (info (.ptr .int) pos) a.get [receiver id pos true]

def read (a : Names) (id pos call : String) := Stmt.ret (some
  (.cast (info .int pos) "LValueToRValue"
    (.unary (info .int pos .lvalue) "*" false (get a id call))))

def observed (V : View) (γ : GName) (m : Memory) (s : Unique.Site) (x : Unique.Holding)
    (z : Exit) : Ensures :=
  fun e out ev => iprop(⌜e = z ∧ ev = [] ∧ V.supports out s (Unique.targetOf x) ∧
    Changes m out 1 (fun _ => False)⌝ ∗ V.own γ s x)

/-- Borrow precisely the value permission to dereference the observer's
    pointer. Return it before handing the handle back to the caller. -/
theorem readValue (ops : Ops p a V) (name : localAt m s)
    (live : V.supports m s (some j)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ p (.live (.exec (read a s.id pos call) :: k) vs m) m
      (V.own γ s (some (j,n))) k vs (observed V γ m s (some (j,n)) (.ret (.num n))) := by
  intro hist post frame next
  let tail := Instr.unary (info .int pos .lvalue) "*" false ::
    .cast (info .int pos) "LValueToRValue" :: .jump .ret :: k
  have path : To p (.live (.exec (read a s.id pos call) :: k) vs m)
      (.live (.eval (get a s.id call) :: tail) vs m) :=
    To.step rfl rfl (To.step rfl rfl (Segment.one rfl rfl))
  apply path.wp
  refine ((ops.read γ m s (some (j,n)) tail vs live ordinary room).nullary
    (i := info (.ptr .int) call) (recv (pos := call) ops.toLaws live name true))
    hist post frame ?_
  intro e out ev
  unfold kept
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,_,after,effect⟩ := facts
  ihave ⟨X,K⟩ := V.borrow γ s j n $$ H
  ihave %value := Indexed.agreement $$ [$W $X]
  obtain ⟨b,slot⟩ := value
  ihave H := K $$ %n X
  have done := next (.ret (.num n)) out []
  simp only [resume,observed,List.append_nil] at done
  simp only [resume,Unique.ptr,Unique.targetOf,Option.map_some,List.append_nil,tail]
  iapply (Unique.Caller.load (pos := pos) (ops.target after) slot).wp done
  iframe W H F
  ipureintro
  exact ⟨trivial,trivial,after,effect⟩

structure Empty where
  pos : String
  value : String
  fail : Stmt

namespace Empty
variable (t : Empty)
def tag := info .bool t.pos
def stmt (a : Names) (id : String) := Stmt.branch
  (.binary t.tag "!=" (get a id t.pos) (null t.value)) t.fail .skip
def rest (k : Code) := Instr.choose t.tag [.exec t.fail] [.exec .skip] :: k

theorem finish (reverse : Bool) (zero : m.blocks[0]? = some none) :
    To p (.live (.binary t.tag "!=" reverse :: t.rest k)
      (.ptr .null :: .ptr .null :: vs) m) (.live k vs m) := by
  refine To.step (u := .live (t.rest k) (.num 0 :: vs) m) ?_ rfl
    (To.step rfl rfl (Exec.skip k vs))
  change [applyBinary t.tag "!=" reverse (t.rest k) (.ptr .null :: .ptr .null :: vs) m] ++
    (if ("!=" == "==" || "!=" == "!=") && m.unspecifiedEq .null .null then
      [.live (t.rest k) (boolean ("!=" == "==") :: vs) m] else []) = _
  rw [(null_specified .null zero).1]
  cases reverse <;> rfl

theorem inspect {K : Code} {stack : Stack} (ops : Ops p a V)
    (name : localAt m s) (live : V.supports m s none)
    (zero : m.blocks[0]? = some none) (ordinary : Object.Ordinary K)
    (room : m.blocks.size + 1 ≤ 2^31)
    (suffix : ∀ out : Memory, out.blocks[0]? = some none →
      To p (.live K (.ptr .null :: stack) out) (.live k vs out)) :
    Rule γ p (.live (.eval (get a s.id t.pos) :: K) stack m) m
      (V.own γ s none) k vs (observed V γ m s none .fall) := by
  intro hist post frame next
  refine ((ops.read γ m s none K stack live ordinary room).nullary
    (i := info (.ptr .int) t.pos) (recv (pos := t.pos) ops.toLaws live name true))
    hist post frame ?_
  intro e out ev
  unfold kept
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,_,after,effect⟩ := facts
  have done := next .fall out []
  simp only [resume,observed,List.append_nil] at done
  simp only [resume,Unique.ptr,Unique.targetOf,Option.map_none,List.append_nil]
  iapply (suffix out (effect.dead _ zero)).wp done
  iframe W H F
  ipureintro
  exact ⟨trivial,trivial,after,effect⟩

theorem check (ops : Ops p a V) (name : localAt m s) (live : V.supports m s none)
    (zero : m.blocks[0]? = some none) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ p (.live (.exec (t.stmt a s.id) :: k) vs m) m
      (V.own γ s none) k vs (observed V γ m s none .fall) := by
  intro hist post frame next
  let l := get a s.id t.pos
  let r := null t.value
  have path : To p (.live (.exec (t.stmt a s.id) :: k) vs m)
      (.live (.eval (.binary t.tag "!=" l r) :: t.rest k) vs m) := Segment.one rfl rfl
  apply path.wp
  apply wp_next
  intro u step
  have plan : CoreLife.outgoing p (.live (.eval (.binary t.tag "!=" l r) :: t.rest k) vs m) =
      [.live (.eval l :: .eval r :: .binary t.tag "!=" false :: t.rest k) vs m,
       .live (.eval r :: .eval l :: .binary t.tag "!=" true :: t.rest k) vs m] := rfl
  have mem := CoreLife.mem_outgoing.mpr step
  rw [plan] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp only [RollbackTrace.observe,List.append_nil]
  · exact t.inspect (K := .eval r :: .binary t.tag "!=" false :: t.rest k) (stack := vs)
      ops name live zero ordinary room
      (fun _ z => (Unique.Caller.eval_null _ _).trans (t.finish false z)) hist post frame next
  · apply To.wp (Unique.Caller.eval_null _ _)
    exact t.inspect (K := .binary t.tag "!=" true :: t.rest k) (stack := .ptr .null :: vs)
      ops name live zero ordinary room (fun _ z => t.finish true z) hist post frame next
end Empty

structure Plan where
  transfer : Test
  empty : Empty
  deref : String
  observe : String

def Plan.code (c : Plan) (a : Names) (l r : String) (k : Code) :=
  Instr.exec (c.transfer.stmt a l r) :: .exec (c.empty.stmt a l) ::
    .exec (read a r c.deref c.observe) :: k

def received (V : View) (γ : GName) (m : Memory) (s d : Unique.Site) (j : Nat) (n : Int) :
    Ensures :=
  fun e out ev => iprop(⌜e = .ret (.num n) ∧ ev = [] ∧ V.supports out s none ∧
    V.supports out d (some j) ∧ Changes m out 3 (fun i => i = s.member ∨ i = d.member)⌝ ∗
    V.own γ s none ∗ V.own γ d (some (j,n)))

theorem Laws.keep (laws : Laws V) {k : Nat} (h : V.supports m s q)
    (effect : Changes m out k (fun _ => False)) : V.supports out s q :=
  laws.frame h (fun j lt _ => effect.same j lt id)

/-- Start immediately after construction. The transfer succeeds, the
    source reports null, then the destination lends the original integer.
    Both live owners are returned to the pending cleanup continuation. -/
theorem consume (ops : Ops p a V) (c : Plan) (ok : c.transfer.yes = true)
    (ne : s.root ≠ d.root) (left : localAt m s) (right : localAt m d)
    (src : V.supports m s (some j)) (dst : V.supports m d none)
    (zero : m.blocks[0]? = some none) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 3 ≤ 2^31) :
    Rule γ p (.live (c.code a s.id d.id k) vs m) m
      iprop(V.own γ s (some (j,n)) ∗ V.own γ d none) k vs (received V γ m s d j n) := by
  intro hist post frame next
  let last := Instr.exec (read a d.id c.deref c.observe) :: k
  let tail := Instr.exec (c.empty.stmt a s.id) :: last
  refine send (k := tail) (vs := vs) (x := some (j,n)) (y := none)
    ops c.transfer ok.symm ne left right src dst zero ordinary (by omega) hist post frame ?_
  intro e u ev
  simp only [sent,source,destination,moves,Option.isSome_some,Option.isNone_none,
    Bool.and_self,↓reduceIte,Unique.targetOf,Option.map_some,Option.map_none,true_and]
  iintro ⟨W,⟨%facts,S,D⟩,F⟩
  obtain ⟨rfl,rfl,l,r,first⟩ := facts
  have size := first.size
  simp only [resume,List.append_nil]
  iapply c.empty.check (k := last) (vs := vs) (γ := γ) ops (left.after first.scopes) l
    (first.dead _ zero) ordinary (by omega) hist post iprop(V.own γ d (some (j,n)) ∗ frame) ?_
    $$ [$W $S $D $F]
  intro e v ev
  unfold observed
  iintro ⟨W,⟨%facts,S⟩,D,F⟩
  obtain ⟨rfl,rfl,l,second⟩ := facts
  have size' := second.size
  simp only [resume,List.append_nil]
  iapply readValue (k := k) (vs := vs) (γ := γ) (n := n) (pos := c.deref) (call := c.observe)
    ops ((right.after first.scopes).after second.scopes) (ops.keep r second)
    ordinary (by omega) hist post iprop(V.own γ s none ∗ frame) ?_ $$ [$W $D $S $F]
  intro e out ev
  unfold observed
  iintro ⟨W,⟨%facts,D⟩,S,F⟩
  obtain ⟨rfl,rfl,r,third⟩ := facts
  iapply next (.ret (.num n)) out []
  unfold received
  iframe W S D F
  ipureintro
  exact ⟨rfl,rfl,ops.keep l third,r,
    (first.trans (second.widen (fun _ bad => bad.elim))).trans
      (third.widen (fun _ bad => bad.elim))⟩

theorem rejectOccupied (c : Plan) (ok : c.transfer.yes = true) (j k : Nat) (x y : Int) :
    ¬ moves (some (j,x)) (some (k,y)) = c.transfer.yes := by
  rw [ok]
  simp [moves]

#print axioms send
#print axioms readValue
#print axioms Empty.check
#print axioms consume
#print axioms rejectOccupied

end Owner.Client
