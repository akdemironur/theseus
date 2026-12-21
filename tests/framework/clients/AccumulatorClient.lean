import AccumulatorPublic
import Theseus.Logic.ReturnRules

/-! Representation-independent clients of a bounded accumulator. A caller
    can test any number of advances, including rejection, and finish with
    a const observation. The early return arms are actual substatements
    of the input. A proof that the branches bypass them is required. -/
noncomputable section
namespace Accumulator.Client
open Theseus Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Names where
  ctor : String
  advance : String
  get : String

structure Check where
  accept : Bool
  testLoc : String
  callLoc : String
  reject : Stmt

structure Plan where
  id : String
  ctorLoc : String
  argLoc : String
  start : Int
  tests : List Check
  getLoc : String

def ty := Ty.record "Accumulator"

def receiver (id pos : String) (observer : Bool) :=
  let tag := Info.mk ty .lvalue pos
  let obj := Expr.var tag id
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (if observer then .cast tag "NoOp" obj else obj)

def Check.call (t : Check) (a : Names) (id : String) :=
  Expr.call ⟨.bool,.prvalue,t.callLoc⟩ a.advance [receiver id t.callLoc false]

def Check.cond (t : Check) (a : Names) (id : String) :=
  if t.accept then Expr.unary ⟨.bool,.prvalue,t.testLoc⟩ "!" false (t.call a id)
  else t.call a id

def Check.stmt (t : Check) (a : Names) (id : String) :=
  Stmt.branch (t.cond a id) t.reject .skip

def getCall (a : Names) (id pos : String) :=
  Expr.call ⟨.int,.prvalue,pos⟩ a.get [receiver id pos true]

def body (a : Names) (id pos : String) (ts : List Check) : List Stmt :=
  ts.map (·.stmt a id) ++ [.ret (some (getCall a id pos))]

def Plan.declare (d : Plan) (a : Names) :=
  Stmt.decl ⟨d.id,ty,false⟩ (.construct ⟨ty,.prvalue,d.ctorLoc⟩ a.ctor
    [.lit ⟨.int,.prvalue,d.argLoc⟩ d.start])

def Plan.main (d : Plan) (a : Names) :=
  Stmt.block (.seq [d.declare a] :: body a d.id d.getLoc d.tests)

/-- The only receiver facts the caller needs. They concern the local
    variable's name and address, independently of the private fields. -/
structure Local (m : Memory) (id : String) (addr : Addr) : Prop where
  lookup : m.lookup id = .ok (.loc addr)
  nz : addr.block ≠ 0
  standalone : ∃ b, m.blocks[addr.block]? = some (some b) ∧
    addr.index < b.size ∧ b.arraySite = none

variable {p : Program} {m mid out : Memory} {id pos : String} {addr : Addr} {k : Code} {vs : Stack}
    {d : Nat} {W : Nat → Prop} {t : Check} {a : Names} {n : Int} {ts : List Check}

theorem Local.preserve (l : Local m id addr) (step : Changes m out d W) :
    Local out id addr := by
  obtain ⟨b,hb,lt,plain⟩ := l.standalone
  obtain ⟨cells,hc⟩ := step.shape _ _ hb
  exact ⟨by simpa only [Memory.lookup,step.scopes] using l.lookup,l.nz,_,hc,lt,plain⟩

theorem Local.eval (l : Local m id addr) (observer : Bool) :
    Eval p (receiver id pos observer) m (.ptr addr) m := by
  obtain ⟨b,hb,lt,plain⟩ := l.standalone
  have ptr : m.address (.loc addr) = .ok (.ptr addr) := by
    simp [Memory.address,Memory.element,Memory.storageAt,l.nz,hb,lt,plain,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  apply Object.addressOf _ ptr
  cases observer with
  | false => exact Eval.var l.lookup
  | true => exact Eval.cast (Eval.var l.lookup) (by decide) rfl

def code (a : Names) (id pos : String) (ts : List Check) (k : Code) :=
  (body a id pos ts).map Instr.exec ++ k

theorem ordinary (ok : Object.Ordinary k) : Object.Ordinary (code a id pos ts k) := by
  induction ts with
  | nil => exact ok
  | cons _ _ ih => exact ih

namespace Check
variable (t : Check) (a : Names) (id : String) (k : Code)

def choose := Instr.choose (t.cond a id).info [.exec t.reject] [.exec .skip] :: k
def tail := if t.accept then Instr.unary ⟨.bool,.prvalue,t.testLoc⟩ "!" false :: t.choose a id k
            else t.choose a id k

theorem ordinary (ok : Object.Ordinary k) : Object.Ordinary (t.tail a id k) := by
  unfold tail
  split <;> exact ok

theorem enter :
    To p (.live (.exec (t.stmt a id) :: k) vs m)
      (.live (.eval (t.call a id) :: t.tail a id k) vs m) := by
  refine To.step (u := .live (.eval (t.cond a id) :: t.choose a id k) vs m) rfl rfl ?_
  unfold cond tail
  split
  · exact Segment.one rfl rfl
  · exact .refl

theorem pass :
    To p (.live (t.tail a id k) (boolean t.accept :: vs) m) (.live k vs m) := by
  have skip : To p (.live (t.choose a id k) (.num 0 :: vs) m) (.live k vs m) :=
    To.step rfl rfl (Exec.skip k vs)
  unfold tail
  cases t.accept with
  | false => exact skip
  | true => exact To.step rfl rfl skip
end Check

def Accepted : Int → List Check → Prop
  | _, [] => True
  | x, t::ts => response x = boolean t.accept ∧ Accepted (next x) ts

def answer : Int → List Check → Int
  | x, [] => x
  | x, _::ts => answer (next x) ts

variable {S : Type} {V : Accumulator.View S} {s : S} {γ : GName}

/-- Preserve every intermediate charge and write set. The refusal
    case and the last observation must retire a slot without writing. -/
inductive Effects (V : Accumulator.View S) (s : S) : Int → List Check → Memory → Memory → Prop
  | observe {m out : Memory} {n : Int} : Changes m out 1 (fun _ => False) → Effects V s n [] m out
  | checked {m mid out : Memory} {n : Int} {t : Check} {ts : List Check} : response n = boolean t.accept →
      Changes m mid 1 (fun j => n ≠ 10 ∧ V.writes s j) →
      Effects V s (next n) ts mid out → Effects V s n (t::ts) m out

theorem Effects.total (h : Effects V s n ts m out) :
    Changes m out (ts.length + 1) (V.writes s) := by
  induction h with
  | observe change => exact change.widen (fun _ bad => bad.elim)
  | checked _ change _ ih =>
    rw [List.length_cons,Nat.add_comm _ 1]
    exact (change.widen (fun _ w => w.2)).trans ih

def result (V : Accumulator.View S) (γ : GName) (s : S) (n : Int) (ts : List Check)
    (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .ret (.num (answer n ts)) ∧ ev = [] ∧ Bound (answer n ts) ∧
    V.supports out s ∧ Effects V s n ts m out⌝ ∗ V.own γ s (answer n ts))

theorem consume (ops : Spec p a.advance a.get V) (binding : Local m id (V.loc s))
    (live : V.supports m s) (range : Bound n) (oks : Accepted n ts)
    (ok : Object.Ordinary k) (room : m.blocks.size + (ts.length + 1) ≤ 2^31) :
    Rule γ p (.live (code a id pos ts k) vs m) m (V.own γ s n) k vs (result V γ s n ts m) := by
  induction ts generalizing m n with
  | nil =>
    intro hist post frame resumeCaller
    have path : To p (.live (code a id pos [] k) vs m)
        (.live (.eval (getCall a id pos) :: .jump .ret :: k) vs m) := Segment.one rfl rfl
    apply path.wp
    apply To.wp Arguments.call1
    apply To.wp (binding.eval true _ _)
    refine ops.get γ m s n _ (.jump .ret :: k) vs live range ok room hist post frame ?_
    intro e out ev
    unfold Accumulator.result
    iintro ⟨W,⟨%facts,H⟩,F⟩
    obtain ⟨rfl,rfl,bound,support,change⟩ := facts
    have ret := resumeCaller (.ret (.num n)) out []
    simp only [resume,result,answer] at ret
    simp only [resume]
    iapply ret $$ [$W $F H]
    iframe H
    ipureintro
    exact ⟨trivial,trivial,bound,support,.observe change⟩
  | cons t ts ih =>
    intro hist post frame resumeCaller
    let tail := code a id pos ts k
    apply To.wp (t.enter a id tail)
    apply To.wp Arguments.call1
    apply To.wp (binding.eval false _ _)
    have ordinaryTail := t.ordinary a id tail (ordinary ok)
    simp only [List.length_cons] at room
    refine ops.advance γ m s n _ _ vs live range ordinaryTail (by omega) hist post frame ?_
    intro e mid ev
    unfold Accumulator.result
    iintro ⟨W,⟨%facts,H⟩,F⟩
    obtain ⟨rfl,rfl,bound,support,change⟩ := facts
    obtain ⟨reply,rest⟩ := oks
    have size := change.size
    have more := ih (binding.preserve change) support bound rest (by omega)
    have finish : Rule γ p (.live tail vs mid) mid (V.own γ s (next n)) k vs
        (result V γ s n (t::ts) m) := by
      refine more.consequence .rfl ?_
      intro e out ev
      simp only [result,answer]
      iintro ⟨%facts,H⟩
      iframe H
      ipureintro
      exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,
        .checked reply change facts.2.2.2.2⟩
    simp only [resume,reply,List.append_nil]
    iapply (t.pass a id tail).wp (finish hist post frame resumeCaller) $$ [$W $H $F]

/-- In the two-call boundary case, the first call can change the
    accumulator. Both the refused call and get preserve every old block. -/
theorem refusal {first second : Check} (h : Effects V s 9 [first,second] m out) :
    first.accept = true ∧ second.accept = false ∧
    ∃ atLimit refused, Changes m atLimit 1 (V.writes s) ∧
      Changes atLimit refused 1 (fun _ => False) ∧ Changes refused out 1 (fun _ => False) := by
  cases h with
  | checked ok gain rest =>
    cases rest with
    | checked no refuse read =>
      cases read with
      | observe last =>
        refine ⟨?_,?_,_,_,gain.widen (fun _ w => w.2),
          refuse.widen (fun _ w => w.1 rfl),last⟩
        · cases h : first.accept
          · rw [h] at ok
            cases ok
          · rfl
        · cases h : second.accept
          · rfl
          · rw [h] at no
            cases no

theorem rejectDouble {first second : Check} (wrong : second.accept = true) :
    ¬ Accepted 9 [first,second] := by
  intro accepted
  have bad : response (next 9) = boolean second.accept := accepted.2.1
  rw [wrong] at bad
  cases bad

def Reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)

/-- A provider initializes the one local in a fresh caller block and
    later consumes it at the actual leave instruction. The constructor's
    charge counts new block indices, excluding the initial null slot.
    Nothing here assumes the result of a test or of a method call. -/
structure Lifetime (p : Program) (a : Names) (V : Accumulator.View S)
    (plan : Plan) (cost : Nat) where
  site : S
  installed : Memory
  live : V.supports installed site
  binding : Local installed plan.id (V.loc site)
  slots : installed.blocks.size = 1 + cost
  declare : ∀ γ k vs, Object.Ordinary k → Bound plan.start →
    Rule γ p (.live (.exec (.seq [plan.declare a]) :: k) vs ({} : Memory).enter)
      ({} : Memory).enter iprop(emp) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out = installed⌝ ∗
        V.own γ site plan.start))
  leave : ∀ γ k vs m n spent, Object.Ordinary k → Bound n → V.supports m site →
    Changes installed m spent (V.writes site) →
    Rule γ p (.live (.leave :: k) vs m) m (V.own γ site n) k vs
      (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ out.scopes = [{}] ∧
        out.blocks.size = m.blocks.size ∧ Reclaimed out⌝))

def ending : Code := [.jump .ret,.endCall "main" .int]
def tail : Code := [.leave,.endCall "main" .int]

def Complete (p : Program) (z : Int) (slots : Nat) : Prop :=
  ∀ γ post, (∀ out, out.scopes = [{}] → out.blocks.size = slots → Reclaimed out →
    iprop(heap γ out ⊢ wp p (.live ending [.num z] out) [] post)) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] post)

variable {plan : Plan} {cost : Nat}

theorem verify (entry : initial p = .live [.exec (plan.main a),.endCall "main" .int] [] {})
    (ops : Spec p a.advance a.get V) (life : Lifetime p a V plan cost)
    (range : Bound plan.start) (oks : Accepted plan.start plan.tests)
    (room : 1 + cost + (plan.tests.length + 1) ≤ 2^31) :
    Complete p (answer plan.start plan.tests) (1 + cost + (plan.tests.length + 1)) := by
  intro γ post finish
  rw [entry]
  apply To.wp Arguments.block
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := ({} : Memory).enter)
    (fun _ _ h => h) rfl) ?_
  have ok : Object.Ordinary tail := fun _ _ => rfl
  have setup := life.declare γ (code a plan.id plan.getLoc plan.tests tail) [] (ordinary ok) range
  have run := consume (γ := γ) (pos := plan.getLoc) (vs := []) ops life.binding life.live
    range oks ok (by rw [life.slots]; exact room)
  let z := answer plan.start plan.tests
  have done :
      heap γ life.installed ∗ V.own γ life.site plan.start ⊢
        wp p (.live (code a plan.id plan.getLoc plan.tests tail) [] life.installed) [] post := by
    refine run.use ?_
    intro e m ev
    unfold result
    iintro ⟨W,%facts,H⟩
    obtain ⟨rfl,rfl,bound,support,trace⟩ := facts
    have change := trace.total
    have ret : To p (.live (.jump .ret :: tail) [.num z] m)
        (.live (.leave :: ending) [.num z] m) := Segment.one rfl rfl
    have close := life.leave γ ending [.num z] m z _ (fun _ _ => rfl) bound support change
    have cleanup : heap γ m ∗ V.own γ life.site z ⊢
        wp p (.live (.leave :: ending) [.num z] m) [] post := by
      refine close.use ?_
      intro e out ev
      iintro ⟨W,%facts⟩
      obtain ⟨rfl,rfl,scopes,size,empty⟩ := facts
      simp only [resume,List.nil_append]
      iapply finish out scopes (by rw [size,change.size,life.slots]) empty $$ W
    simp only [resume,List.nil_append]
    unfold z at ret cleanup
    iapply ret.wp cleanup $$ [$W $H]
  have declare : heap γ ({} : Memory).enter ∗ iprop(emp) ⊢
      wp p (.live (.exec (.seq [plan.declare a]) :: code a plan.id plan.getLoc plan.tests tail)
        [] ({} : Memory).enter) [] post := by
    refine setup.use ?_
    intro e m word
    iintro ⟨W,%facts,H⟩
    obtain ⟨rfl,rfl,rfl⟩ := facts
    simp only [resume,List.nil_append]
    iapply done $$ [$W $H]
  refine BIBase.Entails.trans ?_ declare
  iintro W
  iframe

theorem Complete.verified {z : Int} {slots : Nat} (run : Complete p z slots) :
    VerifiedMain p (· = z) (fun _ => False) := by
  intro γ
  apply run
  intro out scopes _ _
  have empty : out.actions = [] := by simp [Memory.actions,scopes,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

def Entry (p : Program) (a : Names) (d : Plan) :=
  initial p = .live [.exec (d.main a),.endCall "main" .int] [] {}

theorem step (entry : Entry p a plan) (start : plan.start = 3)
    (tests : plan.tests.map Check.accept = [true])
    (ops : Spec p a.advance a.get V) (life : Lifetime p a V plan cost)
    (room : 1 + cost + 2 ≤ 2^31) : Complete p 4 (1 + cost + 2) := by
  obtain ⟨t,rest,eq,accept,more⟩ := List.map_eq_cons_iff.mp tests
  have shape : plan.tests = [t] := by simpa [List.map_eq_nil_iff.mp more] using eq
  have ok : Accepted plan.start plan.tests := by
    rw [start,shape]
    exact ⟨by rw [accept]; rfl,trivial⟩
  have closed := verify entry ops life (by rw [start]; unfold Bound; decide) ok
    (by rw [shape]; exact room)
  rw [start,shape] at closed
  exact closed

theorem refuse (entry : Entry p a plan) (start : plan.start = 9)
    (tests : plan.tests.map Check.accept = [true,false])
    (ops : Spec p a.advance a.get V) (life : Lifetime p a V plan cost)
    (room : 1 + cost + 3 ≤ 2^31) : Complete p 10 (1 + cost + 3) := by
  obtain ⟨t,rest,eq,accept,more⟩ := List.map_eq_cons_iff.mp tests
  obtain ⟨u,tail,eq',reject,last⟩ := List.map_eq_cons_iff.mp more
  have shape : plan.tests = [t,u] := by simpa [eq',List.map_eq_nil_iff.mp last] using eq
  have ok : Accepted plan.start plan.tests := by
    rw [start,shape]
    exact ⟨by rw [accept]; rfl,by rw [reject]; rfl,trivial⟩
  have closed := verify entry ops life (by rw [start]; unfold Bound; decide) ok
    (by rw [shape]; exact room)
  rw [start,shape] at closed
  exact closed

#print axioms step
#print axioms refuse
#print axioms consume
#print axioms Effects.total
#print axioms refusal
#print axioms rejectDouble
#print axioms verify
#print axioms Complete.verified
end Accumulator.Client
