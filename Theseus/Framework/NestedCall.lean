import Theseus.Framework.StackExtension
import Theseus.Library.Padding
import Theseus.Logic.MethodArgument
import Theseus.Library.Comparison
import Theseus.Logic.ManyRules

/-! Direct calls in a branch. Only the member rule can pin the receiver
as the first operand. The branch test itself uses the machine rule
covering both operand orders and unspecified pointer comparisons. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

variable {p : Program} {name cls key id : String} {f : Extension} {m mid out : Memory}
  {a other : Addr} {arg : Arg} {e obj : Expr} {i j k l : Info} {b c : Block}
  {v w : Value} {n count : Nat}

theorem FramedEffect.atReceiver {code : Code} {vs : Stack}
    (call : FramedEffect p name a [] m out v n) (f : Extension)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (phase : dispatchPhase (f.apply m) (.loc a) code = .loc a)
    (room : m.blocks.size + f.cost + n ≤ 2^31) :
    To p (.live (.eval (.call i name [obj]) :: code) vs (f.apply m))
      (.live code (v :: vs) (padded (f.apply out) n)) :=
  Arguments.call1.trans ((receiver _ _).trans (call.run f rfl phase (by rwa [f.size])))

structure Nested (p : Program) (f : Extension) (e : Expr) (m out : Memory) (v : Value) (n : Nat) : Prop where
  size : out.blocks.size = m.blocks.size
  run : ∀ code vs, Object.Ordinary code →
    To p (.live (.eval e :: code) vs (f.apply m)) (.live code (v :: vs) (padded (f.apply out) n))

theorem Nested.call (body : FramedEffect p name a [] m out v n)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (room : m.blocks.size + f.cost + n ≤ 2^31) :
    Nested p f (.call i name [obj]) m out v n :=
  ⟨body.size,fun _ _ ordinary => body.atReceiver f receiver (ordinary _ _) room⟩

theorem Nested.unary (body : FramedEffect p name a [w] mid out v n)
    (method : isMethod p name = true)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (operand : Nested p f e m mid w count)
    (room : m.blocks.size + f.cost + count + n ≤ 2^31) :
    Nested p f (.call i name [obj,e]) m out v (count+n) := by
  refine ⟨body.size.trans operand.size,?_⟩
  intro code vs ordinary
  refine (Arguments.member method).trans ((receiver _ _).trans ?_)
  refine (operand.run (.invoke i name [0,1] :: code) (.ptr a :: vs) (fun _ _ => ordinary _ _)).trans ?_
  rw [← padded_add]
  let after := f.thenDo (.holes count)
  exact body.run after rfl (ordinary _ _) (by rw [after.size,operand.size]; simpa [after,Extension.thenDo,
    Extension.holes,Nat.add_assoc] using room)

theorem methodKey (d : Definition p)
    (shape : (d.fn.params.head?.map Param.id) = some "this") : isMethod p d.key = true := by
  cases hh : d.fn.params with
  | nil => simp [hh] at shape
  | cons a rest =>
    have id : a.id = "this" := by simpa [hh] using shape
    simp [isMethod,d.found]
    right
    generalize d.fn = fn at hh ⊢
    cases fn
    cases hh
    simpa using id

theorem address {x : String} (o : Direct m a b cls) (lookup : m.lookup x = .ok (.loc a))
    (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.var j x)) m (.ptr a) m := by
  cases i
  cases ty
  exact Object.addressOf (Eval.var lookup) o.address

theorem thisValue {k : Info} (o : Direct m a b cls) (ok : arg.distinct) (n : Nat) :
    Eval p (.unary i "*" false (.cast j "LValueToRValue" (.var k "this")))
      (padded (body cls a arg m) n) (.loc a) (padded (body cls a arg m) n) := by
  have lt := (Array.getElem?_eq_some_iff.mp o.present).choose
  have h := (Extension.holes n).direct (o.inside (arg := arg))
  exact Eval.dereference (readThis ok (by omega) o.runtime) h.designate

def alternatives (p : Program) (m : Memory) (i : Info) (l r : Expr) (k : Code) (vs : Stack) :=
  CoreLife.outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m)

def comparisons (m : Memory) (i : Info) (l r : Expr) (k : Code) (vs : Stack) : List State :=
  [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
   .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m]

def Both (p : Program) (m : Memory) (i : Info) (l r : Expr) :=
  alternatives p m i l r = comparisons m i l r

theorem Both.outgoing {r : Expr} (plan : Both p m i e r) (k : Code) (vs : Stack) :
    alternatives p m i e r k vs = comparisons m i e r k vs :=
  congrFun (congrFun plan k) vs

theorem roots {x y : Nat} {info : Info} (left : Direct m ⟨x,0⟩ b cls) (right : Direct m ⟨y,0⟩ c cls)
    (rootL : b.position = none) (rootR : c.position = none)
    (free : id ≠ "this") (result : i.ty = .bool) (ty : l.ty = .ptr (.record cls))
    (plan : Both p (body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m) i
      (.cast j "LValueToRValue" (.var k "this")) (.unary l "&" false (.var info id))) :
    let ctx := body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m
    Eval p (.binary i "!=" (.cast j "LValueToRValue" (.var k "this"))
      (.unary l "&" false (.var info id))) ctx (boolean (x != y)) ctx := by
  intro ctx
  let arg := Arg.record id cls ⟨y,0⟩
  have L : Direct ctx ⟨x,0⟩ b cls := left.inside
  have R : Direct ctx ⟨y,0⟩ c cls :=
    right.transport (Library.Method.prior (Array.getElem?_eq_some_iff.mp right.present).choose)
      (Library.Method.runtime right.runtime)
  have a : Library.Root ctx x (.record cls) := ⟨_,L.present,rootL,L.derived,L.ty,L.bound⟩
  have b' : Library.Root ctx y (.record cls) := ⟨_,R.present,rootR,R.derived,R.ty,R.bound⟩
  have lt := (Array.getElem?_eq_some_iff.mp left.present).choose
  obtain ⟨_,get,read⟩ := Library.Method.receiver (arg := arg) (cls := cls) (a := ⟨x,0⟩) (m := m)
    free (by omega)
  exact a.eval_ne b' result plan.outgoing (Eval.cast (Eval.var get) (by decide) read)
    (address R Library.Method.record ty)

def InMethod (d : Definition p) (cls : String) (a : Addr) (arg : Arg)
    (ss : List Stmt) (m out : Memory) (v : Value) (cost spent : Nat) :=
  ∀ k vs, Object.Ordinary k →
    To p (.live (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k)
      vs (padded (body cls a arg m) spent))
      (.live k (v :: vs) (padded out cost))

namespace InMethod
variable {p : Program} {d : Definition p} {m mid out : Memory} {ss : List Stmt}
  {a other : Addr} {b c : Block} {cls id : String} {arg : Arg} {e : Expr}
  {i j k l u : Info} {n count spent x y : Nat} {v w : Value}

theorem enter (d : Definition p) (arg : Arg) (root : Direct m a b cls)
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      d.fn.result,.seq [.block ss],true⟩) (plain : isVirtual d.key = false)
    (active : b.phase = .live ∨ b.phase = .destroying) (valid : arg.valid m)
    (enough : arg.cost ≤ n)
    (exec : ∀ _ : m.blocks.size + n ≤ 2^31, InMethod d cls a arg ss m out v n 0) :
    OrdinaryEffect p d.key a arg.values m out v n := by
  intro i order stack k vs gathered ordinary room
  have defn := d.found
  rw [shape] at defn
  refine (enter_checked (arg := arg) plain defn (ordinary _ _) root.runtime (by omega) valid
    root.mostDerived (root.checkCall active) root.recordName gathered).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (exec room _ _ ordinary))

theorem branch {flag : Bool} {yes no : Stmt}
    (test : Eval p e (padded (body cls a arg m) spent) (boolean flag)
      (padded (body cls a arg m) spent))
    (tail : InMethod d cls a arg ((if flag then yes else no) :: ss) m out v n spent) :
    InMethod d cls a arg (.branch e yes no :: ss) m out v n spent := by
  intro k vs ordinary
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  let rest := ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k
  refine To.step (u := .live (.eval e :: choice :: rest) vs (padded (body cls a arg m) spent))
    rfl rfl ?_
  refine (test _ _).trans ?_
  cases flag
  · exact (To.choose (b := false) rfl).trans (tail _ _ ordinary)
  · exact (To.choose (b := true) rfl).trans (tail _ _ ordinary)

theorem skip (tail : InMethod d cls a arg ss m out v n spent) :
    InMethod d cls a arg (.skip :: ss) m out v n spent :=
  fun k vs ordinary => (Exec.skip _ _).trans (tail k vs ordinary)

def branchScope (cls : String) (a : Addr) (arg : Arg) (spent : Nat) :=
  (((Extension.call cls a arg).thenDo .scope).thenDo (.holes spent)).thenDo .scope

theorem ordinaryBody {k : Code} (ordinary : Object.Ordinary k) (ss : List Stmt) :
    Object.Ordinary (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k) := by
  induction ss with
  | nil => exact fun _ _ => ordinary _ _
  | cons _ _ ih => exact fun _ _ => ih _ _

theorem braced (step : Nested p (branchScope cls a arg spent) e m mid w count)
    (tail : InMethod d cls a arg ss mid out v n (spent+count)) :
    InMethod d cls a arg (.block [.eval e] :: ss) m out v n spent := by
  intro k vs ordinary
  let rest := ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k
  have active : Object.Ordinary (.drop :: .leave :: rest) :=
    fun m v => ordinaryBody (d := d) ordinary ss m v
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval e :: .drop :: .leave :: rest) vs
    (padded (body cls a arg m) spent).enter) rfl rfl ?_
  refine (step.run _ _ active).trans ?_
  refine (Segment.one rfl rfl).trans ?_
  refine (To.leave rfl).trans ?_
  have after := tail k vs ordinary
  rw [← padded_add] at after
  exact after

theorem ret (cost : arg.cost = 1) (result : spent + 1 = n)
    (read : Eval p e (padded (body cls a arg m) spent) v (padded (body cls a arg m) spent)) :
    InMethod d cls a arg [.ret (some e)] m m v n spent := by
  intro k vs ordinary
  subst n
  refine (Arguments.ret read).trans ((Arguments.jumpScope rfl).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (padded (frame cls a arg m) spent)) rfl rfl ?_
  exact (Library.Method.leave_padded cost spent).trans (Segment.one rfl rfl)

theorem compareRoots {yes no : Stmt} {flag : Bool}
    (left : Direct m ⟨x,0⟩ b cls) (right : Direct m ⟨y,0⟩ c cls)
    (rootL : b.position = none) (rootR : c.position = none)
    (free : id ≠ "this") (result : i.ty = .bool) (ty : l.ty = .ptr (.record cls))
    (plan : Both p (body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m) i
      (.cast j "LValueToRValue" (.var k "this")) (.unary l "&" false (.var u id)))
    (known : (x != y) = flag)
    (tail : InMethod d cls ⟨x,0⟩ (.record id cls ⟨y,0⟩)
      ((if flag then yes else no) :: ss) m out v n 0) :
    InMethod d cls ⟨x,0⟩ (.record id cls ⟨y,0⟩)
      (.branch (.binary i "!=" (.cast j "LValueToRValue" (.var k "this"))
        (.unary l "&" false (.var u id))) yes no :: ss) m out v n 0 := by
  have eval := roots left right rootL rootR free result ty plan
  rw [known] at eval
  exact branch eval tail

theorem addressThis (h : Direct m a b cls) (free : arg.distinct) (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))))
      ((branchScope cls a arg spent).apply m) (.ptr a)
      ((branchScope cls a arg spent).apply m) := by
  cases i
  cases ty
  have valid := (branchScope cls a arg spent).direct h
  let ctx := (branchScope cls a arg spent).apply m
  have nz : m.blocks.size ≠ 0 := by
    have := (Array.getElem?_eq_some_iff.mp h.present).choose
    omega
  have name : ctx.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩) := by
    cases arg <;> simp only [Arg.distinct] at free
    all_goals
      simp [ctx,branchScope,Extension.thenDo,Extension.scope,Extension.call,Extension.holes,padded,
        frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup]
      try simp [beq_eq_false_iff_ne.mpr (Ne.symm free)]
      try rfl
  have bind : ctx.blocks[m.blocks.size]? = some (some (Library.Method.self cls a)) := by
    have bound : m.blocks.size < (frame cls a arg m).blocks.size := by
      rw [frame_size]; cases arg <;> simp [Arg.cost]
    refine (Object.holes_at bound spent).trans ?_
    cases arg <;> simp [frame,Arg.attach,Array.getElem?_push]
  have load : ctx.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr a) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,bind,↓reduceIte]
    rfl
  exact Object.addressOf (Eval.dereference (Eval.cast (Eval.var name) (by decide) load)
    valid.designate) valid.address

theorem addressOther (h : Direct m other c cls) (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.var j id))
      ((branchScope cls a (.record id cls other) spent).apply m) (.ptr other)
      ((branchScope cls a (.record id cls other) spent).apply m) :=
  address ((branchScope cls a (.record id cls other) spent).direct h) (Library.Method.record (cls := cls) (a := a)) ty

end InMethod

end Theseus.Framework
