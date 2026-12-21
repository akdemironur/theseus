import Theseus.Framework.JointLoop
import Theseus.Framework.Occurrence
import Theseus.Logic.Compound
import Theseus.Logic.Arguments

/-! Opt-in recognition of two adjacent signed additions at the end of
an ordinary loop body. Keep every earlier statement as a residual and
replay the exact selected syntax. The polynomial describes mathematical
integers. Safety obligations follow the source expression tree. -/
namespace Theseus.Framework.Recurrence
open Logic Logic.Indexed

structure Point where
  x : Int
  y : Int
  deriving Repr, DecidableEq

inductive Timing
  | old
  | updated
  deriving Repr, DecidableEq

/-- A bare copy performs no multiply or constant addition. -/
inductive Input
  | copy
  | affine (a b : Int) (plus times factor offset : String)
  deriving Repr

def Input.a : Input → Int
  | .copy => 1
  | .affine a .. => a

def Input.b : Input → Int
  | .copy => 0
  | .affine _ b .. => b

def Input.eval (input : Input) (x : Int) := input.a * x + input.b

def Input.Safe (x : Int) : Input → Prop
  | .copy => True
  | .affine a b .. => Fits a ∧ Fits b ∧ Fits (a*x) ∧ Fits (a*x+b)

structure Pair where
  x : String
  y : String
  d : Int
  input : Input
  timing : Timing
  inc : String
  stride : String
  add : String
  read : String
  deriving Repr

def l (atLoc : String) : Info := ⟨.int,.lvalue,atLoc⟩
def r (atLoc : String) : Info := ⟨.int,.prvalue,atLoc⟩

def Input.expr (x : Expr) : Input → Expr
  | .copy => x
  | .affine a b plus times factor offset =>
    .binary (r plus) "+" (.binary (r times) "*" (.lit (r factor) a) x) (.lit (r offset) b)

namespace Pair
variable (w : Pair)

def count : Stmt :=
  .eval (.binary (l w.inc) "+=" (.var (l w.inc) w.x) (.lit (r w.stride) w.d))

def accumulate : Stmt :=
  .eval (.binary (l w.add) "+=" (.var (l w.add) w.y)
    (w.input.expr (.cast (r w.read) "LValueToRValue" (.var (l w.read) w.x))))

def code : List Stmt := match w.timing with
  | .old => [w.accumulate,w.count]
  | .updated => [w.count,w.accumulate]

def sample (p : Point) := match w.timing with
  | .old => p.x
  | .updated => p.x + w.d

def step (p : Point) : Point := ⟨p.x+w.d,p.y + w.input.eval (w.sample p)⟩

structure Safe (p : Point) : Prop where
  x : Fits p.x
  y : Fits p.y
  literal : Fits w.d
  count : Fits (p.x + w.d)
  rhs : w.input.Safe (w.sample p)
  total : Fits (w.step p).y

/-- Simultaneous coefficients after substituting the first write, if
present. The shifted intercept is a ghost, never a runtime operation. -/
def intercept := match w.timing with
  | .old => w.input.b
  | .updated => w.input.a*w.d + w.input.b

theorem normalize (p : Point) :
    (w.step p).y = p.y + (w.input.a*p.x + w.intercept) := by
  simp only [step,Input.eval,sample,intercept]
  cases w.timing <;> simp [Int.mul_add,Int.add_assoc]

def run (start : Point) : Nat → Point
  | 0 => start
  | k+1 => w.step (run start k)

structure Closed (start : Point) (k : Nat) (p : Point) : Prop where
  count : p.x = start.x + w.d * k
  sum : 2 * (p.y - start.y) =
    2 * (k : Int) * (w.input.a * start.x + w.intercept) +
      w.input.a * w.d * k * ((k : Int) - 1)

theorem initial (start : Point) : w.Closed start 0 start := by
  constructor <;> simp

theorem preserve {s p : Point} {k : Nat} (inv : w.Closed s k p) :
    w.Closed s (k+1) (w.step p) := by
  constructor
  · change p.x + w.d = _
    rw [inv.count,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_assoc]
  · rw [w.normalize,inv.count,Int.natCast_succ]
    have old := inv.sum
    grind

theorem closed (s : Point) (k : Nat) : w.Closed s k (w.run s k) := by
  induction k with
  | zero => exact w.initial s
  | succ _ ih => exact w.preserve ih

theorem unique {s p q : Point} {k : Nat} (hp : w.Closed s k p) (hq : w.Closed s k q) :
    p = q := by
  have ex := hp.count.trans hq.count.symm
  have ey := hp.sum.trans hq.sum.symm
  cases p; cases q
  congr <;> simp_all only <;> omega

end Pair

private inductive Op
  | tick (x : String) (d : Int) (inc stride : String)
  | add (y x : String) (input : Input) (site read : String)

private def parse (s : Stmt) : Except (List String) Op := do
  let .eval (.binary ⟨.int,.lvalue,pos⟩ "+=" (.var ⟨.int,.lvalue,lhs⟩ id) e) := s
    | throw ["expected a signed int compound addition"]
  unless pos = lhs do throw [pos,"left operand position mismatch"]
  match e with
  | .lit ⟨.int,.prvalue,whereD⟩ d => return .tick id d pos whereD
  | _ =>
    let (input,read) ← match e with
      | .binary ⟨.int,.prvalue,plus⟩ "+"
          (.binary ⟨.int,.prvalue,times⟩ "*" (.lit ⟨.int,.prvalue,factor⟩ a) x)
          (.lit ⟨.int,.prvalue,offset⟩ b) => pure (Input.affine a b plus times factor offset,x)
      | _ => pure (Input.copy,e)
    let .cast ⟨.int,.prvalue,atRead⟩ "LValueToRValue" (.var ⟨.int,.lvalue,atVar⟩ x) := read
      | throw [pos,"expected an int read or a literal multiple plus a literal"]
    unless atRead = atVar do throw [pos,"read position mismatch"]
    return .add id x input pos atRead

private def bind (x y readX : String) (d : Int) (input : Input) (t : Timing)
    (inc stride add read : String) : Except (List String) Pair := do
  unless x = readX do throw [read,"read of another binder",readX,x]
  if x = y then throw [add,"repeated target",x]
  return ⟨x,y,d,input,t,inc,stride,add,read⟩

def recognize (first second : Stmt) : Except (List String) Pair := do
  match ← parse first, ← parse second with
  | .add y src v add read,.tick x d inc stride => bind x y src d v .old inc stride add read
  | .tick x d inc stride,.add y src v add read => bind x y src d v .updated inc stride add read
  | _,_ => throw ["expected one counter and one accumulator"]

structure Candidate where
  guard : Expr
  earlier : List Stmt
  pair : Pair

def generate (s : Stmt) : Except (List String) Candidate := do
  let .loop test (.block ss) .skip true := s | throw ["expected an ordinary while loop"]
  let b::a::rest := ss.reverse | throw ["missing pair of final statements"]
  return ⟨test,rest.reverse,← recognize a b⟩

def Candidate.loop (c : Candidate) : Stmt :=
  .loop c.guard (.block (c.earlier ++ c.pair.code)) .skip true

inductive RankSource
  | interval (upper : String)
  | suffix (head : String) (record : String)
  deriving Repr, DecidableEq

/-- Rank suggestions are opt-in. The interval needs a positive stride.
The pointer guard needs a representation law for the remaining suffix. -/
def Candidate.rank (c : Candidate) : Except (List String) RankSource := do
  match c.guard with
  | .binary ⟨.bool,.prvalue,_⟩ "<"
      (.cast ⟨.int,.prvalue,_⟩ "LValueToRValue" (.var ⟨.int,.lvalue,_⟩ x))
      (.cast ⟨.int,.prvalue,_⟩ "LValueToRValue" (.var ⟨.int,.lvalue,_⟩ n)) =>
    unless x = c.pair.x ∧ n ≠ x ∧ n ≠ c.pair.y do throw ["guard binder conflict"]
    unless c.pair.d > 0 do throw [c.pair.stride,"nonpositive stride"]
    return .interval n
  | .binary ⟨.bool,.prvalue,_⟩ "!="
      (.cast ⟨.ptr (.record a),.prvalue,_⟩ "LValueToRValue"
        (.var ⟨.ptr (.record b),.lvalue,_⟩ id))
      (.cast ⟨.ptr (.record t),.prvalue,_⟩ "NullToPointer" (.lit ⟨.ptr .void,.prvalue,_⟩ 0)) =>
    unless a = b ∧ b = t ∧ id ≠ c.pair.x ∧ id ≠ c.pair.y do throw ["pointer guard conflict"]
    return .suffix id a
  | _ => throw ["need a guard and rank proof"]

/-- Recognition proposes a candidate. The occurrence and full loop
equations must hold independently before invoking the execution proof. -/
structure Bound {p : Program} {d : Definition p} (site : VC.LoopSite d)
    (o : Occurrence) (pos : Nat) (c : Candidate) : Prop where
  selected : p.funcs[pos]? = some d.fn
  found : (Occurrence.Node.stmt d.fn.body).atPath o.path = some (.stmt site.statement)
  generated : generate site.statement = .ok c
  replay : site.statement = c.loop
  distinct : c.pair.x ≠ c.pair.y

def Bound.origin {p : Program} {d : Definition p} {site : VC.LoopSite d}
    {o : Occurrence} {pos : Nat} {c : Candidate} (h : Bound site o pos c) :
    Occurrence.At p o d.key d.signature pos (.stmt c.loop) :=
  ⟨d,rfl,h.selected,rfl,h.replay ▸ h.found⟩

def Bound.atUpdate {p : Program} {d : Definition p} {site : VC.LoopSite d}
    {o : Occurrence} {pos : Nat} {c : Candidate} (h : Bound site o pos c)
    (i : Nat) (s : Stmt) (atIndex : c.pair.code[i]? = some s) :
    Occurrence.At p ((o.child 1).child (c.earlier.length + i))
      d.key d.signature pos (.stmt s) := by
  have body : Occurrence.At p (o.child 1) d.key d.signature pos
      (.stmt (.block (c.earlier ++ c.pair.code))) := h.origin.below rfl
  refine body.below ?_
  simp [Occurrence.Node.edge,List.getElem?_append_right,atIndex]

def Bound.trace {p : Program} {d : Definition p} {site : VC.LoopSite d}
    {o : Occurrence} {pos : Nat} {c : Candidate} (_ : Bound site o pos c) : String :=
  let step := fun i => ((o.child 1).child (c.earlier.length + i)).render
  let w := c.pair
  s!"{d.key} [{pos}] {o.render}, updates {step 0}, {step 1}, " ++
    s!"x={w.x} y={w.y} read={repr w.timing} d={w.d} a={w.input.a} b={w.intercept}, " ++
    s!"rank={repr c.rank}, earlier={c.earlier.length}"

def intervalRank (endX : Int) (p : Point) := (endX - p.x).toNat

theorem intervalDrop {w : Pair} {p : Point} {endX : Int} (more : p.x < endX)
    (forward : 0 < w.d) : intervalRank endX (w.step p) < intervalRank endX p := by
  simp only [intervalRank,Pair.step]
  omega

def pairRank (base hi lo : Nat) := base * hi + lo

theorem pairDrop {base hi lo nextHi nextLo : Nat} (bound : nextLo < base)
    (lex : nextHi < hi ∨ nextHi = hi ∧ nextLo < lo) :
    pairRank base nextHi nextLo < pairRank base hi lo := by
  unfold pairRank
  rcases lex with h|⟨rfl,h⟩
  · have le := Nat.mul_le_mul_left base h
    rw [Nat.mul_succ] at le
    omega
  · omega

/-- Rank comes from the source suffix. Charges come from the selected
phase-three decision including the final guard, even on an early stop. -/
theorem paidMove {σ α β} (D : JointLoop.Model σ α β) {z t : JointLoop.Cursor σ α}
    (move : D.Move z t) :
    t.rest.length < z.rest.length ∧ t.paid + D.slots t = z.paid + D.slots z :=
  ⟨by cases move; simp,D.chargeMove move⟩

theorem paidStop {σ α β} (D : JointLoop.Model σ α β) {z : JointLoop.Cursor σ α}
    (stop : (D.turn z).flag = false) :
    z.paid + D.slots z = z.paid + (D.turn z).fee :=
  congrArg (z.paid + ·) (D.chargeStop stop)

section
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {w : Pair} {s t : Point}
  {x y : Int} {id pos : String} {a : Addr} {b : Block} {g : Nat}

private theorem lit (safe : Fits x) :
    Eval p (.lit (r pos) x) m (.num x) m := by
  have same : literal (r pos) x = .num x := by
    change convert .int x = _
    have eq := arithmetic_int safe
    unfold arithmetic at eq
    split at eq
    · contradiction
    · exact Except.ok.inj eq
  rw [← same]
  exact Eval.lit

theorem Input.execute {input : Input} (whereX : m.lookup id = .ok (.loc a))
    (cellX : Slot m a b g .int .live (.num x)) (ok : input.Safe x) :
    Eval p (input.expr (.cast (r pos) "LValueToRValue" (.var (l pos) id)))
      m (.num (input.eval x)) m := by
  have read : Eval p (.cast (r pos) "LValueToRValue" (.var (l pos) id)) m (.num x) m :=
    eval_read (Eval.var whereX) cellX (by simp)
  cases input with
  | copy => simpa [expr,eval,Input.a,Input.b] using read
  | affine u v plus times factor offset =>
    obtain ⟨uFit,vFit,product,sum⟩ := ok
    have mul : Eval p (.binary (r times) "*" (.lit (r factor) u)
        (.cast (r pos) "LValueToRValue" (.var (l pos) id))) m (.num (u*x)) m := by
      refine Eval.binary (lit uFit) read rfl rfl rfl ?_
      change (arithmetic .int (u*x)).bind (fun z => Except.ok (m,z)) = _
      rw [arithmetic_int product]; rfl
    exact Eval.add rfl (fun _ _ => rfl) mul (lit vFit) sum

structure Slots where
  counter : Addr
  total : Addr
  gx : Nat
  gy : Nat

namespace Slots
variable {h : Slots} {xs ys : List Stmt}

def writes (h : Slots) (j : Nat) := j = h.counter.block ∨ j = h.total.block

structure Live (h : Slots) (w : Pair) (s : Point) (m : Memory) : Prop where
  different : h.counter ≠ h.total
  count : m.lookup w.x = .ok (.loc h.counter)
  sum : m.lookup w.y = .ok (.loc h.total)
  x : ∃ b, Slot m h.counter b h.gx .int .live (.num s.x)
  y : ∃ b, Slot m h.total b h.gy .int .live (.num s.y)

def own (h : Slots) (γ : GName) (s : Point) : Assertion :=
  iprop(integer γ h.counter h.gx s.x ∗ integer γ h.total h.gy s.y)

/-- The physical run, spatial update and post-state refer to the very
same endpoint. Neither the rank nor the step count supplies the charge. -/
structure Effect (h : Slots) (p : Program) (w : Pair) (xs : List Stmt)
    (s t : Point) (m out : Memory) : Prop where
  path : ∀ k vs, To p (.live (xs.map Instr.exec ++ k) vs m) (.live k vs out)
  live : h.Live w t out
  footprint : Changes m out 0 h.writes
  update : ∀ γ, heap γ m ∗ h.own γ s ⊢ |==> (heap γ out ∗ h.own γ t)

theorem Effect.seq {u : Point} {mid : Memory} (one : h.Effect p w xs s t m mid)
    (two : h.Effect p w ys t u mid out) : h.Effect p w (xs ++ ys) s u m out := by
  refine ⟨?_,two.live,one.footprint.trans two.footprint,?_⟩
  · intro k vs
    rw [List.map_append,List.append_assoc]
    exact (one.path _ _).trans (two.path _ _)
  intro γ
  iintro S
  imod one.update γ $$ S with T
  iapply two.update γ $$ T

theorem Live.tick (live : h.Live w s m) (d : Fits w.d) (safe : Fits (s.x+w.d)) :
    ∃ out, h.Effect p w [w.count] s ⟨s.x+w.d,s.y⟩ m out := by
  obtain ⟨b,slot⟩ := live.x
  obtain ⟨c,other⟩ := live.y
  have run : Exec p w.count m (put m h.counter b (.num (s.x+w.d))) :=
    Exec.discard (eval_increase rfl (lit d) (Eval.var live.count) slot safe)
  refine ⟨_,fun _ _ => run _ _,⟨live.different,live.count,live.sum,
    ⟨_,slot.after trivial⟩,slot.frame other live.different _⟩,
    Changes.write slot _ (.inl rfl),?_⟩
  intro γ
  exact Indexed.write_frame (w := .num (s.x+w.d)) slot trivial (integer γ h.total h.gy s.y)

theorem Live.add (live : h.Live w s m) (ok : w.input.Safe s.x)
    (safe : Fits (s.y+w.input.eval s.x)) :
    ∃ out, h.Effect p w [w.accumulate] s ⟨s.x,s.y+w.input.eval s.x⟩ m out := by
  obtain ⟨b,slot⟩ := live.y
  obtain ⟨c,other⟩ := live.x
  have run : Exec p w.accumulate m (put m h.total b (.num (s.y+w.input.eval s.x))) :=
    Exec.discard (eval_increase rfl (Input.execute live.count other ok) (Eval.var live.sum)
      slot safe)
  refine ⟨_,fun _ _ => run _ _,⟨live.different,live.count,live.sum,
    slot.frame other live.different.symm _,⟨_,slot.after trivial⟩⟩,
    Changes.write slot _ (.inr rfl),?_⟩
  intro γ
  simp only [own]
  iintro ⟨W,X,Y⟩
  imod Indexed.write (w := .num (s.y+w.input.eval s.x)) slot trivial $$ [$W $Y] with ⟨W,Y⟩
  imodintro
  iframe

theorem execute (live : h.Live w s m) (ok : w.Safe s) :
    ∃ out, h.Effect p w w.code s (w.step s) m out := by
  have total := ok.total
  have rhs := ok.rhs
  unfold Pair.code Pair.step
  unfold Pair.step at total
  unfold Pair.sample at total rhs ⊢
  cases order : w.timing <;> rw [order] at total rhs
  · obtain ⟨_,one⟩ := live.add (p := p) rhs total
    obtain ⟨out,two⟩ := one.live.tick (p := p) ok.literal ok.count
    exact ⟨out,one.seq two⟩
  · obtain ⟨_,one⟩ := live.tick (p := p) ok.literal ok.count
    obtain ⟨out,two⟩ := one.live.add (p := p) rhs total
    exact ⟨out,one.seq two⟩

end Slots

theorem Bound.apply {d : Definition p} {site : VC.LoopSite d}
    {o : Occurrence} {pos k : Nat} {c : Candidate} {h : Slots}
    (verified : Bound site o pos c) (inv : c.pair.Closed s k t)
    (live : h.Live c.pair t m) (safe : c.pair.Safe t) :
    site.statement = c.loop ∧ ∃ out,
      h.Effect p c.pair c.pair.code t (c.pair.step t) m out ∧
      c.pair.Closed s (k+1) (c.pair.step t) := by
  obtain ⟨out,actual⟩ := Slots.execute (p := p) live safe
  exact ⟨verified.replay,out,actual,c.pair.preserve inv⟩

end
end Theseus.Framework.Recurrence
