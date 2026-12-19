import Theseus.Framework.ActivationMode
import Theseus.Framework.Write

/-! A source-level companion to the activation WP. Retain a universal
machine segment up to the exact re-entry state for trace observations. -/
namespace Theseus.Framework.Cut
open Logic Logic.Source Activation

def Body {p : Program} (c : Context p) (ss : List Stmt)
    (m : Memory) (target : State) (w : Word) : Prop :=
  Segment p (.live (c.code ss) c.stack m) target w

def Cleaning {p : Program} (c : Context p) (pend : Pending)
    (xs : List (String × Value)) (m : Memory) (target : State) (w : Word) : Prop :=
  Segment p (.live (pendingCode xs (pend.code c.ret)) (pend.values c.stack) m) target w

variable {p : Program} {i : Info} {m mid out : Memory} {t : State} {w u : Word}
  {k : Code} {vs stack : Stack} {c : Context p} {ss : List Stmt} {e : Expr}
  {xs : List (String × Value)} {d : String} {obj : Value} {pend : Pending}

theorem start {order : List Nat} {args : Stack} (d : Definition p)
    (gathered : gather order stack = (args,vs))
    (shape : d.fn.body = .block (block d))
    (free : isMethod p d.key = false) (direct : isVirtual d.key = false)
    (throwing : d.fn.nonThrowing = false)
    (ok : enterFunction p d.key args k vs m = .ok (.live
      (.exec d.fn.body :: .endCall d.key d.fn.result :: k) vs (entry d args m)))
    (body : Body ⟨d,k,vs⟩ (block d) (entry d args m).enter t w) :
    Segment p (.live (.invoke i d.key order :: k) stack m) t w := by
  have path := d.enterBlock (i := i) (k := k) shape free direct gathered
    (by rw [throwing]; exact ok : enterFunction p d.key args k vs m = .ok
        (.live (.exec d.fn.body :: .endCall d.key d.fn.result ::
          barrier d.fn.nonThrowing k) vs (entry d args m)))
  rw [throwing] at path
  exact path.trans body

theorem Body.statement {st : Stmt} (step : Exec p st m out)
    (next : Body c ss out t w) : Body c (st :: ss) m t w :=
  (step (c.code ss) c.stack).trans next

theorem Body.branch {yes no : Stmt} {P : Prop}
    (test : Test p (Access m) e P)
    (onTrue : P → Body c (yes :: ss) m t w)
    (onFalse : ¬P → Body c (no :: ss) m t w) :
    Body c (.branch e yes no :: ss) m t w := by
  classical
  by_cases h : P
  · exact (Framework.branch (k := c.code ss) (vs := c.stack) test
      (fun _ => .refl) (fun ne => (ne h).elim)).trans (onTrue h)
  · exact (Framework.branch (k := c.code ss) (vs := c.stack) test
      (fun h' => (h h').elim) (fun _ => .refl)).trans (onFalse h)

theorem Body.call {a : Addr} {name : String} {n z : Int} {b : Block} {slot : Addr}
    (site : CallLocal) (spec : Write p name n z z)
    (key : site.key = refName name)
    (space : m.reserveLocal site.target = .ok (mid,slot))
    (arg : Eval p site.arg mid (.loc a) mid)
    (live : HasInt mid a b n)
    (init : (putInt mid a b z).initScalar slot (.num z) = .ok out)
    (next : Body c ss out t w) :
    Body c (site.source :: ss) m t w := by
  let tail := Instr.initLocal site.info site.target slot :: c.code ss
  have path := spec site.info tail c.stack mid a b live
  rw [← key] at path
  have pre : To p (.live (.exec site.source :: c.code ss) c.stack m)
      (.live (.invoke site.info site.key [0] :: tail) (.loc a :: c.stack) mid) := by
    refine To.compose Arguments.seq ?_
    refine To.compose (Arguments.declCall space) ?_
    exact Arguments.call1.trans (arg _ _)
  refine pre.trans (path.trans ?_)
  exact (Arguments.initInt (id := site.id) init).trans next

theorem Body.ret {n : Int} (read : Reads p (Access m) e n)
    (next : unwind .ret (c.code ss) = .leave :: .jump .ret :: c.ret)
    (clean : Cleaning c (.returns (.num n)) m.actions m t w) :
    Body c (.ret (some e) :: ss) m t w :=
  ((Arguments.ret (read m (fun _ _ h => h))).trans
    (Drain.nil.untilJump (ys := m.actions) rfl next)).trans clean

theorem Body.raise {n : Int}
    (read : Reads p (Access m.enter) e n)
    (ty : e.info.ty = .int) (runtime : m.enter.inConstant = false)
    (alloc : m.enter.newException .int (.num n) = .ok (exception m n))
    (safe : escapesCleanup (raised m n) (.drop :: .leave :: c.code ss) = false)
    (empty : (exception m n).1.actions = [])
    (next : nextUnwind (raised m n) (c.code ss) = .cleanup [.leave] c.ret)
    (clean : Cleaning c (.throws (raised m n)) (exception m n).1.leave.actions
      (exception m n).1.leave t w) :
    Body c (.block [.eval (.raise i (some e))] :: ss) m t w := by
  have path := throwBlock (i := i) (out := (exception m n).1) (v := (exception m n).2)
    (vs := c.stack) (k := c.code ss) (read _ (fun _ _ h => h)) ty runtime alloc safe empty
  exact (path.trans (Drain.nil.untilRaise
    (ys := (exception m n).1.leave.actions) rfl next)).trans clean

theorem Cleaning.explicit (spec : Dispose p d obj mid out u)
    (queue : xs = (d,obj) :: xs.tail) (input : m = mid)
    (next : Cleaning c pend xs.tail out t w) :
    Cleaning c pend xs m t (u ++ w) := by
  subst mid
  generalize xs.tail = ys at queue next
  subst xs
  exact (spec (pendingCode ys (pend.code c.ret)) (pend.values c.stack)).trans next

def receiver (xs : List (String × Value)) : Addr :=
  match xs with
  | (_, .loc a) :: _ => a
  | _ => .null

theorem Cleaning.scalar {a : Addr}
    (queue : xs = ("",.loc a) :: xs.tail)
    (valid : missingReplacement m (.loc a) = none)
    (plain : m.implicitDestruction (.loc a) = .ok m) (leaf : m.memberActions (.loc a) = [])
    (next : Cleaning c pend xs.tail (m.finishDestruction (.loc a)) t w) :
    Cleaning c pend xs m t w := by
  generalize xs.tail = ys at queue next
  subst xs
  exact (Dispose.leaf (p := p) valid plain leaf
    (pendingCode ys (pend.code c.ret)) (pend.values c.stack)).trans next

theorem Cleaning.done (queue : xs = []) (quiet : m.leave.actions = [])
    (last : t = resume c.k c.stack pend.result m.leave.leave) :
    Cleaning c pend xs m t [] := by
  subst xs t
  refine To.step (u := .live (pend.code c.ret) (pend.values c.stack) m.leave) rfl rfl ?_
  cases pend
  · exact Drain.nil.jump quiet rfl
  · exact Drain.nil.propagate quiet rfl

end Theseus.Framework.Cut
