import Theseus.Framework.PrivateScalar
import Theseus.Framework.Route
import Theseus.Framework.SpatialMode
import Theseus.Logic.SourceMode

/-! A suspended source body and an ordered cleanup queue. All program
    points denote triples over the original machine and quantify over
    the postcondition of the caller. -/
noncomputable section
namespace Theseus.Framework.Activation
open Logic Logic.Source Iris Iris.BI
local bi (IProp CppGF)

def prepended (w : Word) (Q : Ensures) : Ensures :=
  fun e m v => Q e m (w ++ v)

structure Context (p : Program) where
  callee : Definition p
  k : Code
  stack : Stack

variable {p : Program} {γ : GName} {i : Info} {m mid out : Memory} {s t : State}
  {P S R F : Assertion} {Q : Ensures} {u : Word} {k rest : Code} {vs stack : Stack}
  {c : Context p} {ss : List Stmt} {hs : List Held} {e : Expr}
  {xs : List (String × Value)} {d : String} {obj : Value}

def Context.ret (c : Context p) : Code :=
  .endCall c.callee.key c.callee.fn.result :: c.k

def Context.code (c : Context p) (ss : List Stmt) : Code :=
  ss.map Instr.exec ++ .leave :: c.ret

/-- The remaining statements in one lexical scope. Private integer
permissions are held by the activation throughout the body. -/
def Body (γ : GName) (c : Context p) (ss : List Stmt)
    (m : Memory) (P : Assertion) (hs : List Held) (Q : Ensures) : Prop :=
  Triple γ p (.live (c.code ss) c.stack m) m (covered γ P hs) c.k c.stack Q

inductive Pending where
  | returns (value : Value)
  | throws (ex : ExceptionObject)

def Pending.result : Pending → Exit
  | .returns v => .value v
  | .throws ex => .raised ex

def Pending.values (vs : Stack) : Pending → Stack
  | .returns v => v :: vs
  | .throws _ => vs

def Pending.code (k : Code) : Pending → Code
  | .returns _ => .jump .ret :: k
  | .throws ex => .propagate ex :: k

/-- Keep the initial action list. Destructor calls can change memory,
    so re-reading the list after each step would be unsound. -/
def Cleaning (γ : GName) (c : Context p) (pending : Pending)
    (xs : List (String × Value)) (m : Memory) (P : Assertion) (hs : List Held)
    (Q : Ensures) : Prop :=
  Triple γ p (.live (pendingCode xs (pending.code c.ret)) (pending.values c.stack) m)
    m (covered γ P hs) c.k c.stack Q

/-- Use a single-effect contract and pass its exact observation prefix,
    physical memory, stack and resources to the remaining proof. -/
theorem thenAct {exit : Exit} (step : Action γ p s m P rest stack exit out u R)
    (next : Triple γ p (resume rest stack exit out) out R k vs (prepended u Q)) :
    Triple γ p s m P k vs Q := by
  intro hist post
  let K := cont γ p k vs Q hist post
  apply (step.frame K).use
  apply (Triple.frame next K).use
  intro r t word
  unfold K cont prepended
  iintro ⟨W,H,C⟩
  rw [List.append_assoc]
  iapply C $$ %r %t %(u ++ word) W H

theorem sequence (step : To p s t)
    (update : world γ m ∗ P ⊢ |==> (world γ out ∗ S))
    (next : Triple γ p t out S k vs Q) : Triple γ p s m P k vs Q := by
  intro hist post
  apply Segment.wp step
  rw [List.append_nil]
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,H,C⟩
  imod update $$ [$W $H] with ⟨W,H⟩
  imodintro
  iapply next hist post $$ [$W $H $C]

theorem silent (step : To p s t) (next : Triple γ p t m P k vs Q) :
    Triple γ p s m P k vs Q := by
  intro hist post
  apply Segment.wp step
  rw [List.append_nil]
  exact next hist post

def owned (m : Memory) := (m.scopes.headD {}).owned

/-- Proposed entry memory. The entry rule below requires successful
execution at the real caller continuation with this exact store. -/
def entry (d : Definition p) (args : Stack) (m : Memory) :=
  match enterFunction p d.key args [] [] m with
  | .ok (.live _ _ mem) => mem
  | _ => m

def block (d : Definition p) :=
  match d.fn.body with
  | .block ss => ss
  | _ => []

theorem enter {order : List Nat} {args : Stack} (d : Definition p)
    (gathered : gather order stack = (args,vs))
    (shape : d.fn.body = .block (block d))
    (free : isMethod p d.key = false) (direct : isVirtual d.key = false)
    (throwing : d.fn.nonThrowing = false)
    (ok : enterFunction p d.key args k vs m = .ok (.live
      (.exec d.fn.body :: .endCall d.key d.fn.result :: k) vs (entry d args m)))
    (body : Supply γ m (entry d args m).enter (owned (entry d args m)) (fun hs =>
      Body γ ⟨d,k,vs⟩ (block d) (entry d args m).enter P hs Q)) :
    Call γ p i d.key order stack m P k vs Q := by
  obtain ⟨locals,_,issue,proof⟩ := body
  have path := d.enterBlock (i := i) (k := k) shape free direct gathered
    (by rw [throwing]; exact ok : enterFunction p d.key args k vs m = .ok
        (.live (.exec d.fn.body :: .endCall d.key d.fn.result ::
          barrier d.fn.nonThrowing k) vs (entry d args m)))
  rw [throwing] at path
  refine sequence path ?_ proof
  unfold covered
  iintro ⟨W,A⟩
  imod issue $$ W with ⟨W,L⟩
  imodintro
  iframe

theorem Body.statement {st : Stmt}
    (step : ∀ k vs, Action γ p (.live (.exec st :: k) vs m) m P k vs .fall out u R)
    (next : Body γ c ss out R hs (prepended u Q)) :
    Body γ c (st :: ss) m P hs Q :=
  thenAct ((step (c.code ss) c.stack).frame (privateInts γ hs)) next

theorem Body.skip (next : Body γ c ss m P hs Q) : Body γ c (.skip :: ss) m P hs Q :=
  silent (Exec.skip (c.code ss) c.stack) next

theorem Body.branch {yes no : Stmt} {C : Prop}
    (test : Test p (Access m) e C)
    (onTrue : C → Body γ c (yes :: ss) m P hs Q)
    (onFalse : ¬C → Body γ c (no :: ss) m P hs Q) :
    Body γ c (.branch e yes no :: ss) m P hs Q := by
  classical
  by_cases h : C
  · refine silent (t := .live (c.code (yes :: ss)) c.stack m) ?_ (onTrue h)
    exact Framework.branch test (fun _ => .refl) (fun ne => False.elim (ne h))
  · refine silent (t := .live (c.code (no :: ss)) c.stack m) ?_ (onFalse h)
    exact Framework.branch test (fun h' => False.elim (h h')) (fun _ => .refl)

def reserve (site : CallLocal) (m : Memory) :=
  (m.reserveLocal site.target).toOption.getD (m,Addr.null)

def installed (m : Memory) (a : Addr) (z : Int) :=
  (m.initScalar a (.num z)).toOption.getD m

/-- Keep the public cell, a newly issued private point, and the full
    footprint of unrelated arguments across a contracted initializer. -/
theorem Body.call {a : Addr} {g : Nat} {n z : Int} {b slot : Block}
    (site : CallLocal) (spec : RefEffect p site.key n z)
    (part : Take P (point γ a g n) F)
    (space : m.reserveLocal site.target = .ok (reserve site m))
    (kept : Preserves m (reserve site m).1 Addr.null)
    (arg : Eval p site.arg (reserve site m).1 (.loc a) (reserve site m).1)
    (live : HasInt (reserve site m).1 a b n)
    (init : let mid := putInt (reserve site m).1 a b z
            mid.initScalar (reserve site m).2 (.num z) =
              .ok (installed mid (reserve site m).2 z))
    (fresh : Vacant (putInt (reserve site m).1 a b z) (reserve site m).2)
    (result : HasInt (installed (putInt (reserve site m).1 a b z) (reserve site m).2 z)
       (reserve site m).2 slot z)
    (frame : Preserves (putInt (reserve site m).1 a b z)
       (installed (putInt (reserve site m).1 a b z) (reserve site m).2 z) (reserve site m).2)
    (next : Body γ c ss (installed (putInt (reserve site m).1 a b z) (reserve site m).2 z)
      iprop(point γ a g z ∗ F) (⟨(reserve site m).2,slot.generation,z⟩ :: hs) Q) :
    Body γ c (site.source :: ss) m P hs Q := by
  let mid := putInt (reserve site m).1 a b z
  have run := (site.effect (γ := γ) (g := g) (k := c.code ss) (vs := c.stack)
    spec space kept arg live).frame F
  have step := run.frame (privateInts γ hs)
  refine Triple.consequence (P := iprop((point γ a g n ∗ F) ∗ privateInts γ hs))
    ?_ (sep_mono_left part) (fun _ _ _ => .rfl)
  refine thenAct step ?_
  refine sequence (m := putInt (reserve site m).1 a b z)
    (Arguments.initInt (k := c.code ss) (vs := c.stack) (m := mid) (id := site.id) init) ?_ next
  simp only [covered,privateInts]
  iintro ⟨W,H,T⟩
  imod grant (γ := γ) fresh result frame $$ W with ⟨W,Y⟩
  imodintro
  iframe

theorem Body.ret {n : Int} (read : Reads p (Access m) e n)
    (next : unwind .ret (c.code ss) = .leave :: .jump .ret :: c.ret)
    (clean : Cleaning γ c (.returns (.num n)) m.actions m P hs Q) :
    Body γ c (.ret (some e) :: ss) m P hs Q := by
  apply silent _ clean
  exact (Arguments.ret (read m (fun _ _ h => h))).trans
    (Drain.nil.untilJump (ys := m.actions) rfl next)

/-- A braced early return first leaves the innermost scope. -/
theorem Body.bracedRet {n : Int} (read : Reads p (Access m.enter) e n)
    (next : unwind .ret (c.code ss) = .leave :: .jump .ret :: c.ret)
    (clean : Cleaning γ c (.returns (.num n)) m.actions m P hs Q) :
    Body γ c (.block [.ret (some e)] :: ss) m P hs Q := by
  apply silent _ clean
  refine Arguments.block.trans ?_
  refine (Arguments.ret (read m.enter (fun _ _ h => h))).trans ?_
  refine (Drain.nil.jump (rest := .jump .ret :: c.code ss) rfl rfl).trans ?_
  exact Drain.nil.untilJump (ys := m.actions) rfl next

def exception (m : Memory) (n : Int) :=
  (m.enter.newException .int (.num n)).toOption.getD (m.enter, .uninit)

def raised (m : Memory) (n : Int) : ExceptionObject :=
  ⟨.int,(exception m n).2⟩

/-- The frontend can materialize an xvalue cast before loading a local
on an exceptional path. Both casts are checked against the machine. -/
theorem readNoOp {id : String} {j cast : Info} {n : Int} {a : Addr}
    (lookup : m.lookup id = .ok (.loc a)) (load : m.load (.loc a) = .ok (.num n)) :
    Reads p (Access m) (.cast i "LValueToRValue" (.cast cast "NoOp" (.var j id))) n := by
  intro mem valid
  obtain ⟨_,found,val⟩ := valid id n ⟨a,lookup,load⟩
  exact Eval.cast (Eval.cast (Eval.var found) (by decide) rfl) (by decide) val

theorem Body.raise {n : Int}
    (read : Reads p (Access m.enter) e n)
    (ty : e.info.ty = .int) (runtime : m.enter.inConstant = false)
    (alloc : m.enter.newException .int (.num n) = .ok (exception m n))
    (safe : escapesCleanup (raised m n) (.drop :: .leave :: c.code ss) = false)
    (empty : (exception m n).1.actions = [])
    (next : nextUnwind (raised m n) (c.code ss) = .cleanup [.leave] c.ret)
    (frame : Preserves m (exception m n).1.leave Addr.null)
    (clean : Cleaning γ c (.throws (raised m n)) (exception m n).1.leave.actions
      (exception m n).1.leave P hs Q) :
    Body γ c (.block [.eval (.raise i (some e))] :: ss) m P hs Q := by
  have path := throwBlock (i := i) (out := (exception m n).1) (v := (exception m n).2)
    (vs := c.stack) (k := c.code ss) (read _ (fun _ _ h => h)) ty runtime alloc safe empty
  refine sequence (path.trans (Drain.nil.untilRaise
    (ys := (exception m n).1.leave.actions) rfl next)) ?_ clean
  iintro ⟨W,H⟩
  ihave W := keepWorld frame $$ W
  imodintro
  iframe

variable {pend : Pending}

theorem Cleaning.explicit
    (step : ∀ k vs, Action γ p (.live (.destroy d obj :: k) vs mid) mid S k vs .fall out u R)
    (queue : xs = (d,obj) :: xs.tail) (input : m = mid)
    (ready : P ⊢ S)
    (next : Cleaning γ c pend xs.tail out R hs (prepended u Q)) :
    Cleaning γ c pend xs m P hs Q := by
  subst mid
  generalize xs.tail = ys at queue next
  subst xs
  refine Triple.consequence (P := covered γ S hs) ?_ (sep_mono_left ready) (fun _ _ _ => .rfl)
  exact thenAct ((step (pendingCode ys (pend.code c.ret)) (pend.values c.stack)).frame
    (privateInts γ hs)) next

theorem Cleaning.scalar {a : Addr} {g : Nat} {n : Int}
    (queue : xs = ("",.loc a) :: xs.tail)
    (valid : missingReplacement m (.loc a) = none)
    (plain : m.implicitDestruction (.loc a) = .ok m) (leaf : m.memberActions (.loc a) = [])
    (dead : (m.finishDestruction (.loc a)).blocks[a.block]? = some none)
    (frame : Preserves m (m.finishDestruction (.loc a)) a)
    (next : Cleaning γ c pend xs.tail (m.finishDestruction (.loc a)) P hs Q) :
    Cleaning γ c pend xs m P (⟨a,g,n⟩ :: hs) Q := by
  generalize xs.tail = ys at queue next
  subst xs
  refine sequence (Dispose.leaf (p := p) valid plain leaf
    (pendingCode ys (pend.code c.ret)) (pend.values c.stack)) ?_ next
  simp only [covered,privateInts]
  iintro ⟨W,H,A,T⟩
  imod end_point dead frame $$ [$W $A] with W
  imodintro
  iframe

theorem Cleaning.done (queue : xs = []) (quiet : m.leave.actions = [])
    (release : Retire γ m m.leave.leave hs)
    (post : P ⊢ Q pend.result m.leave.leave []) :
    Cleaning γ c pend xs m P hs Q := by
  subst xs
  refine Triple.lift (e := pend.result) (m' := m.leave.leave) (v := []) ?_ ?_
  · refine To.step (u := .live (pend.code c.ret) (pend.values c.stack) m.leave) rfl rfl ?_
    cases pend
    · exact Drain.nil.jump quiet rfl
    · exact Drain.nil.propagate quiet rfl
  · unfold covered
    iintro ⟨W,H,T⟩
    imod release.2 $$ [$W $T] with W
    imodintro
    ihave H := post $$ H
    iframe

end Theseus.Framework.Activation
