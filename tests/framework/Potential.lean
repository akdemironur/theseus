import Theseus.Framework.Potential
import Theseus.Library.Mini.ClientLink
import Theseus.Library.Mini.Witness
import Theseus.Library.Mini.GrowRules

/-! The unit is a slot added to the store, including a later tombstone.
We price vector mutators and the vector destructor of vector.cpp. Reads,
handlers, counter writes and the lifetime of other local objects remain
under the original client proof. Nothing here lowers a call's room check. -/
namespace Theseus.Tests.MiniPotential
open Framework.Potential Library Library.Mini Logic Logic.Indexed

inductive Model
  | live (n cap : Nat)
  | closed
  deriving Repr, DecidableEq

inductive Reply
  | done
  | raised (code : Int)
  | destroyed
  deriving Repr, DecidableEq

abbrev Bill := Receipt Model Reply
abbrev Coeff := Nat × Nat

/-- One Tracked object occupies a root and two fields. Bank a credit
per such block above half-full, plus a separate finalization credit for
each live object. No credit is taken from external plan counters. -/
def phi (c : Coeff) : Model → Nat
  | .closed => 0
  | .live n cap => (3*c.1)*(2*n-cap) + c.2*n

def acceptable (c : Coeff) := decide (9 ≤ 3*c.1 ∧ 2 ≤ c.2)

def derived : Coeff := (search 8 acceptable).get (by decide)

theorem selected : search 8 acceptable = some derived := by decide
theorem coefficients : derived = (3,2) := by decide

def fixed (n cap slots : Nat) (reply : Reply) : Bill :=
  ⟨.live n cap,.live n cap,reply,slots,slots⟩

def fast (c : Coeff) (n cap : Nat) : Bill :=
  ⟨.live n cap,.live (n+1) cap,.done,8,8 + (3*c.1)*2 + c.2⟩

/-- Reallocation costs nine slots per prior item, with a fixed overhead
which includes the optional last copy. Arbitrary reserves can start
below capacity, and the cap can clip doubling. Keep both surcharges. -/
def replace (c : Coeff) (n cap k extra overhead : Nat) : Bill :=
  ⟨.live n cap,.live (n+extra) k,.done,overhead+9*n,
   overhead + (3*c.1)*((cap-n) + (2*n-k) + 2*extra) + c.2*extra⟩

def retire (n cap : Nat) : Bill :=
  ⟨.live n cap,.closed,.destroyed,2*n+2,2⟩

/-- The counters select the first failed copy. At a tie allocation is
attempted first. A negative setting disables that counter. -/
def refused (n cap offset : Nat) (paid : Budget) : Bill :=
  if 0 ≤ paid.allocations ∧ (paid.copies < 0 ∨ paid.allocations ≤ paid.copies) then
    fixed n cap (offset + (16 + 9*paid.allocations.toNat + 2)) (.raised 71)
  else fixed n cap (offset + (16 + 9*paid.copies.toNat + 7)) (.raised 72)

def copy (c : Coeff) (n cap k extra offset : Nat) (b : Budget) : Bill :=
  if b.allocations = 0 then fixed n cap (offset+12) (.raised 71)
  else if Grow.Enough (b.spend .allocation) (n+extra) then
    replace c n cap k extra (offset+17+7*extra)
  else refused n cap offset (b.spend .allocation)

inductive Call
  | grow (k extra : Nat) (b : Budget)
  | push (b : Budget)
  | reserve (move : Bool) (k : Int) (b : Budget)
  | destroy

def quote (c : Coeff) (n cap : Nat) : Call → Bill
  | .grow k extra b => copy c n cap k extra 0 b
  | .push b =>
    if n < cap then
      if b.allocations = 0 then fixed n cap 4 (.raised 71)
      else if b.copies = 0 then fixed n cap 9 (.raised 72)
      else fast c n cap
    else if n = limit then fixed n cap 2 (.raised 73)
    else copy c n cap (Mini.grow n) 1 2 b
  | .reserve move k b =>
    if k > limit then fixed n cap 3 (.raised 73)
    else if k ≤ cap then fixed n cap 2 .done
    else if move then
      if b.allocations = 0 then fixed n cap 11 (.raised 71)
      else if Relocate.Enough b n then replace c n cap k.toNat 0 16
      else fixed n cap (15+8*(b.allocations.toNat-1)) (.raised 71)
    else copy c n cap k.toNat 0 2 b
  | .destroy => retire n cap

variable {n cap k extra offset overhead : Nat} {b : Budget} {c : Coeff}

theorem payFixed {slots : Nat} {reply : Reply} : Paid (phi c) (fixed n cap slots reply) :=
  Nat.le_refl _

theorem payFast : Paid (phi c) (fast c n cap) := by
  have bound := Nat.mul_le_mul_left (3*c.1) (show 2*(n+1)-cap ≤ (2*n-cap)+2 by omega)
  simp only [Paid,fast,phi,Nat.mul_add,Nat.mul_one] at *
  omega

theorem payReplace (enough : 9 ≤ 3*c.1) :
    Paid (phi c) (replace c n cap k extra overhead) := by
  have bound := Nat.mul_le_mul_left (3*c.1)
    (show n + (2*(n+extra)-k) ≤ (2*n-cap) + ((cap-n) + (2*n-k) + 2*extra) by omega)
  have cover := Nat.mul_le_mul_right n enough
  simp only [Paid,replace,phi,Nat.mul_add] at *
  omega

theorem payRetire (enough : 2 ≤ c.2) : Paid (phi c) (retire n cap) := by
  have cover := Nat.mul_le_mul_right n enough
  simp only [Paid,retire,phi]
  omega

theorem payCopy (enough : 9 ≤ 3*c.1) : Paid (phi c) (copy c n cap k extra offset b) := by
  unfold copy refused
  (repeat' split) <;> first | exact payFixed | exact payReplace enough

/-- Both arms use the same universally quantified transition proof.
No inspection of a sample of lengths or a bound on histories suffices. -/
theorem explicit (bounds : 9 ≤ 3*c.1 ∧ 2 ≤ c.2) (call : Call) :
    Paid (phi c) (quote c n cap call) := by
  cases call <;> simp only [quote] <;> (repeat' split) <;>
    first | exact payFixed | exact payFast | exact payCopy bounds.1 |
      exact payReplace bounds.1 | exact payRetire bounds.2

theorem enumerated (foundPair : search 8 acceptable = some c) (call : Call) :
    Paid (phi c) (quote c n cap call) := by
  obtain ⟨a,b⟩ := c
  exact explicit (of_decide_eq_true (found foundPair).2.2) call

theorem manual (call : Call) : Paid (phi (3,2)) (quote (3,2) n cap call) :=
  explicit (by decide) call

theorem automatic (call : Call) : Paid (phi derived) (quote derived n cap call) :=
  enumerated selected call

/- The original postcondition stays intact. The observer additionally
returns the exact slot growth, branch, and resulting dimensions. -/
noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def Reply.matchesExit (e : Exit) (out : Memory) : Reply → Prop
  | .done => e = .value .unit
  | .destroyed => e = .fall
  | .raised code => ∃ j, e = .raised (Catch.object j) ∧
      out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock code))

def Model.realized (v : Mini.View) (s : Site) (out : Memory) : Model → Prop
  | .closed => ∀ j, s.owns j → out.blocks[j]? = some none
  | .live n cap => ∃ u, v.live s u out ∧ u.size = n ∧ u.cap = cap

structure Measured (v : Mini.View) (m : Memory) (s : Site) (r : Bill) (e : Exit)
    (out : Memory) : Prop where
  size : out.blocks.size = m.blocks.size + r.spent
  response : r.reply.matchesExit e out
  final : r.finish.realized v s out

def Reads (v : Mini.View) (m : Memory) (s : Site) (r : Bill) (Q : Ensures) :=
  ∀ e out w, iprop(Q e out w ⊢ ⌜Measured v m s r e out⌝)

variable {v : Mini.View} {pv : PlanView} {s : Site} {q : Mini.State}
  {γ : GName} {m : Memory} {x : Item} {last : Option Item} {req : Int}

private theorem refusalCost {paid final : Budget} {d : Nat} {code : Int}
    (passed : Copy.Passed b n paid) (denied : Copy.Refused paid d code final) :
    refused k cap offset b = fixed k cap (offset + (16+9*n+d)) (.raised code) := by
  obtain ⟨a,b,_⟩ := passed.balance
  unfold Copy.Debited at *
  unfold refused
  cases denied with
  | allocation stop =>
    rw [ite_eq_left (by omega)]
    congr 2
    omega
  | copy earlier stop =>
    rw [ite_eq_right (by omega)]
    congr 2
    omega

theorem measureCopy : Reads v m s
    (copy c q.size q.cap k last.toList.length offset b)
    (Grow.post v pv γ m s q b k last offset) := by
  intro e out w
  unfold copy Grow.post Grow.count
  split
  · dsimp only [Grow.refusedTable]
    iintro ⟨%facts,-⟩
    obtain ⟨ret,_,back,live,_⟩ := facts
    ipureintro
    exact ⟨back.effect.size,⟨_,ret,back.error⟩,⟨q,live,rfl,rfl⟩⟩
  split
  · unfold Grow.completed
    iintro ⟨%u,%paid,%facts,-⟩
    obtain ⟨ret,_,_,_,len,_,cap,step,live,_⟩ := facts
    ipureintro
    refine ⟨?_,ret,⟨u,live,len,cap⟩⟩
    have size := step.effect.size
    unfold Grow.count at len
    dsimp only [replace]
    omega
  · unfold Grow.refusedCopy
    iintro ⟨%r,%facts,-⟩
    obtain ⟨ret,_,_,_,_,passed,denied,back,_,live,_⟩ := facts
    ipureintro
    rw [refusalCost passed denied]
    exact ⟨back.effect.size,⟨_,ret,back.error⟩,⟨q,live,rfl,rfl⟩⟩

theorem measureRejection {d : Nat} {code : Int} :
    Reads v m s (fixed q.size q.cap (d+1) (.raised code)) (rejected v pv γ m s q b d code) := by
  intro e out w
  dsimp only [rejected]
  iintro ⟨%facts,-⟩
  obtain ⟨ret,_,back,live,_⟩ := facts
  ipureintro
  exact ⟨back.effect.size,⟨_,ret,back.error⟩,⟨q,live,rfl,rfl⟩⟩

theorem measurePush : Reads v m s (quote c q.size q.cap (.push b))
    (Push.post v pv γ m s q x b) := by
  simp only [quote,Push.post]
  split
  · unfold Push.inCapacity
    split
    · exact measureRejection
    split
    · exact measureRejection
    intro e out w
    dsimp only [Push.appended]
    iintro ⟨%facts,-⟩
    obtain ⟨ret,_,step,live,_⟩ := facts
    ipureintro
    exact ⟨step.size,ret,⟨_,live,Mini.State.push_size _ _,rfl⟩⟩
  split
  · exact measureRejection
  · exact measureCopy (last := some x)

theorem measureNoop : Reads v m s (fixed q.size q.cap 2 .done)
    (Reserve.unchanged v pv γ m s q b) := by
  intro e out w
  unfold Reserve.unchanged
  iintro ⟨%facts,-⟩
  obtain ⟨ret,_,rfl,live,_⟩ := facts
  ipureintro
  exact ⟨Object.holes_size ..,ret,⟨q,live,rfl,rfl⟩⟩

theorem measureReserve : Reads v m s (quote c q.size q.cap (.reserve false req b))
    (Reserve.post v pv γ m s q b req) := by
  simp only [quote,Reserve.post]
  split
  · exact measureRejection
  split
  · rw [ite_eq_right (show ¬req > q.cap by omega)]
    exact measureNoop
  · rw [ite_eq_left (show req > q.cap by omega)]
    exact measureCopy (last := none)

theorem measureMove : Reads v m s (quote c q.size q.cap (.reserve true req b))
    (Relocate.post v pv γ m s q b req) := by
  simp only [quote,Relocate.post]
  split
  · exact measureRejection
  split
  · exact measureNoop
  rw [ite_eq_left True.intro]
  split
  · exact measureRejection
  split
  · intro e out w
    unfold Relocate.completed
    iintro ⟨%u,%facts,-⟩
    obtain ⟨ret,_,_,len,_,cap,step,live,_⟩ := facts
    ipureintro
    exact ⟨step.effect.size,ret,⟨_,live,len,cap⟩⟩
  · intro e out w
    dsimp only [Relocate.failed]
    iintro ⟨%u,%facts,-⟩
    obtain ⟨ret,_,_,_,_,_,back,_,live,_⟩ := facts
    ipureintro
    exact ⟨back.effect.size,⟨_,ret,back.error⟩,⟨q,live,rfl,rfl⟩⟩

theorem measureDestroy : Reads v m s (retire q.size q.cap) (destroyed pv γ m s q b) := by
  intro e out w
  unfold destroyed
  iintro ⟨%facts,-⟩
  obtain ⟨ret,_,_,step,_,_⟩ := facts
  ipureintro
  exact ⟨step.size,ret,fun j own => step.freed j (.inl own)⟩

/-- Add the bill to a source rule, keeping the exact original public
post, including rollback, handler rights, the plan and every release. -/
def metered (v : Mini.View) (m : Memory) (s : Site) (q : Mini.State)
    (call : Call) (Q : Ensures) : Ensures := fun e out w =>
  let r := quote derived q.size q.cap call
  iprop(⌜Measured v m s r e out ∧ Paid (phi derived) r⌝ ∗ Q e out w)

theorem attach {p : Program} {start : Theseus.State} {P : Assertion} {tail : Code} {vs : Stack}
    {Q : Ensures} {call : Call}
    (raw : Rule γ p start m P tail vs Q)
    (read : Reads v m s (quote derived q.size q.cap call) Q) :
    Rule γ p start m P tail vs (metered v m s q call Q) := by
  refine raw.consequence .rfl ?_
  intro e out w
  dsimp only [metered]
  iintro H
  ihave %bill := read e out w $$ H
  iframe H
  ipureintro
  exact ⟨bill, automatic call⟩

variable {tail : Code} {vs : Stack}

/-- The last argument may be an alias of an item about to expire.
The original membership and plan checks decide whether it is legal. -/
theorem growRule (live : concrete.live s q m) (plan : concretePlan.live q.plan m)
    (legal : b.Legal) (zero : m.blocks[0]? = some none) (source : Grow.Input Tracked.Members m s q last)
    (pos : 0 < k) (hi : k ≤ limit) (fit : Grow.count q last ≤ k)
    (ord : Object.Ordinary tail) (safe : ∀ j, escapesCleanup (Catch.object j) tail = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Invocation γ program growName [.ptr s.loc,.num k,.ptr (Grow.arg last)] m
      (usingPlan concrete concretePlan γ s q b) tail vs
      (metered concrete m s q (.grow k last.toList.length b)
        (Grow.post concrete concretePlan γ m s q b k last 0)) := by
  intro i order stack hd
  exact attach (Grow.implementation linked live plan legal zero source pos hi fit ord safe room
    i order stack hd) measureCopy

theorem pushRule (live : concrete.live s q m) (plan : concretePlan.live q.plan m)
    (legal : b.Legal) (zero : m.blocks[0]? = some none) (source : Append.Input Tracked.Members m s q x)
    (ord : Object.Ordinary tail) (safe : ∀ j, escapesCleanup (Catch.object j) tail = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Invocation γ program pushName [.ptr s.loc,.loc x.loc] m
      (usingPlan concrete concretePlan γ s q b) tail vs
      (metered concrete m s q (.push b) (Push.post concrete concretePlan γ m s q x b)) := by
  intro i order stack hd
  exact attach (Push.implementation linked live plan legal zero source ord safe room
    i order stack hd) measurePush

theorem reserveRule (live : concrete.live s q m) (plan : concretePlan.live q.plan m)
    (legal : b.Legal) (zero : m.blocks[0]? = some none) (fits : Fits req)
    (ord : Object.Ordinary tail) (safe : ∀ j, escapesCleanup (Catch.object j) tail = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Invocation γ program reserveName [.ptr s.loc,.num req] m
      (usingPlan concrete concretePlan γ s q b) tail vs
      (metered concrete m s q (.reserve false req b)
        (Reserve.post concrete concretePlan γ m s q b req)) := by
  intro i order stack hd
  exact attach (Reserve.implementation linked live plan legal zero fits ord safe room
    i order stack hd) measureReserve

theorem moveRule (live : concrete.live s q m) (plan : concretePlan.live q.plan m)
    (legal : b.Legal) (zero : m.blocks[0]? = some none) (fits : Fits req)
    (ord : Object.Ordinary tail) (safe : ∀ j, escapesCleanup (Catch.object j) tail = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Invocation γ program reserveMoveName [.ptr s.loc,.num req] m
      (usingPlan concrete concretePlan γ s q b) tail vs
      (metered concrete m s q (.reserve true req b)
        (Relocate.post concrete concretePlan γ m s q b req)) := by
  intro i order stack hd
  exact attach (Relocate.implementation linked live plan legal zero fits ord safe room
    i order stack hd) measureMove

theorem destroyRule (live : concrete.live s q m) (plan : concretePlan.live q.plan m)
    (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    Rule γ program (.live (.destroy dtorName (.loc s.loc) :: tail) vs m) m
      (usingPlan concrete concretePlan γ s q b) tail vs
      (metered concrete m s q .destroy (destroyed concretePlan γ m s q b)) :=
  attach (destructor linked live plan legal room) measureDestroy
end

/-- The projected call sites are vector.cpp lines 7, 8, 13, 23, 31,
32, 33, and vector retirement on return. The outer handler restores
the failure counters between attempts. The alias at line 31 still
requires Append.Input in pushRule. -/
def sample (c : Coeff) (a : Caller.Input) : List Bill :=
  [quote c 0 0 (.push Budget.initial),
   quote c 1 1 (.push Budget.initial),
   quote c 2 2 (.reserve false a.request a.beforeCopy),
   quote c 2 2 (.reserve true a.request a.beforeMove),
   quote c 2 2 (.push (Caller.unlimited a.afterMove)),
   quote c 3 4 (.reserve true a.capacity (Caller.unlimited (a.afterMove+2)))] ++
  a.noOps.map (fun (k : Nat) => quote c 3 a.capacity (.reserve false k a.funded)) ++
  [quote c 3 a.capacity .destroy]

theorem sequence : Path (phi derived) (.live 0 0) (sample derived input) .closed := by
  simp only [sample,input,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  repeat' refine Path.prepend rfl (automatic _) ?_
  exact .nil _

theorem accounting :
    let rs := sample derived input
    rs.map Receipt.spent = [26,35,34,23,44,43,2,8] ∧
    rs.map Receipt.reply = [.done,.done,.raised 72,.raised 71,.done,.done,.done,.destroyed] ∧
    spent rs = 215 ∧ allowance rs = 224 ∧ spent rs ≤ allowance rs := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact sequence.telescope

/-- The source proof checks peak room, catches and the caller's
remaining cleanup independently. The outcome is the reachability proof
for this exact input. Accounting covers the projected calls alone. -/
theorem client :
    Caller.Entry program file input ∧ Caller.Valid file input ∧
    Caller.Complete program 42 ∧ VerifiedMain program (· = 42) (fun _ => False) ∧
    OutcomeOf program (.normal 42) ∧
    Path (phi derived) (.live 0 0) (sample derived input) .closed :=
  ⟨clientEntry,clientValid,Caller.complete clientEntry clientValid (implementation linked),
    clientVerified,witness,sequence⟩

theorem underpaid (ψ : Model → Nat) :
    let fail := quote (3,2) 2 2 (.reserve false input.request input.beforeCopy)
    ¬ Paid ψ {fail with allowance := 33} := by
  intro fail
  rw [unchanged (by rfl)]
  exact (by decide : ¬34 ≤ 33)

/-- Taking a paid first call directly into a paid operation for a full
two-item vector skips an endpoint. The separate arithmetic checks pass. -/
theorem spliced :
    let first := quote (3,2) 0 0 (.push Budget.initial)
    let fail := quote (3,2) 2 2 (.reserve false input.request input.beforeCopy)
    Paid (phi (3,2)) first ∧ Paid (phi (3,2)) fail ∧
    ¬ Path (phi (3,2)) first.start [first,fail] fail.finish := by
  intro first fail
  refine ⟨enumerated selected _,enumerated selected _,?_⟩
  intro h
  have bad : Model.live 1 1 = Model.live 2 2 := h.tail.starts
  contradiction

/-- Limiting a nearly full vector to the public maximum can prevent
doubling. The ordinary successful growth allowance 46 is then unsound. -/
theorem clipped :
    let n := limit - 1
    let r := quote (3,2) n n (.push Budget.initial)
    ¬ Paid (phi (3,2)) {r with allowance := 46} := by
  unfold Paid
  decide

end Theseus.Tests.MiniPotential
