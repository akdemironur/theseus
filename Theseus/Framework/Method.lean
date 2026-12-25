import Theseus.Framework.ReceiverField
import Theseus.Framework.Expression
import Theseus.Framework.Reference
import Theseus.Library.Direct
import Theseus.Logic.CertifiedMethod

/-! A direct member call. The public source contract names the selected
method and a projected field. The open entry rule works at arbitrary
addresses, generations, stack tails and argument schedules. -/
noncomputable section
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method Iris Iris.BI
local bi (IProp CppGF)

/-- A projection owns one scalar. Other fields remain in the caller's frame. -/
structure Projection where
  (root addr : Addr)
  generation : Nat

structure Projected (c : Projection) (cls key : String) (m : Memory) (b : Block) : Prop where
  object : Direct m c.root b cls
  live : b.phase = .live
  field : ∃ f, b.fields.find? (·.id == key) = some f ∧ f.binding = some c.addr

variable {p : Program} {c : Projection} {m out : Memory} {b q t : Block}
  {cls key id : String} {arg : Arg} {a : Addr} {g : Nat}
  {i j : Info} {e : Expr} {s : Stmt} {ss : List Stmt} {x n z r : Int}

def Projection.view (c : Projection) (cls key : String) : View Int where
  loc := c.root
  live m := ∃ b, Projected c cls key m b
  own γ x := integer γ c.addr c.generation x
  address := by rintro _ ⟨_,h⟩; exact h.object.address

theorem Projected.preserve (h : Projected c cls key m b) {cost : Nat} {W : Nat → Prop}
    (change : Changes m out cost W) : ∃ b', Projected c cls key out b' := by
  obtain ⟨cells,atRoot⟩ := change.shape _ _ h.object.present
  exact ⟨{b with cells}, ⟨{h.object with present := atRoot, runtime := change.runtime h.object.runtime},
    h.live, h.field⟩⟩

theorem Projected.read (h : Projected c cls key m b)
    (value : Slot m c.addr t c.generation .int .live (.num x)) (ok : arg.distinct) :
    (Place.field key).read p (body cls c.root arg m) x := by
  obtain ⟨f,found,bind⟩ := h.field
  intro i j k l u
  exact (ReceiverField.inside h.object found bind ok).read (slot value) (by intro h; cases h)

theorem referenceRead (h : Slot m a q g .int .live (.num n)) :
    (Place.localVar id).read p (body cls c.root (.ref id a) m) n :=
  ⟨a,Library.Method.ref,(slot h).load (by intro h; cases h)⟩

/-- The exact continuation at a normal return with no pending local
destruction. An unhandled exit or live nested scope cannot use this rule. -/
def Returning (p : Program) (m : Memory) (ss : List Stmt) (out : Memory) (v : Value) :=
  ∀ k vs, To p (.live (ss.map Instr.exec ++ k) vs m)
    (.live (.jump .ret :: k) (v :: vs) out)

theorem Returning.next {mid : Memory} {v : Value} (step : Exec p s m mid)
    (more : Returning p mid ss out v) : Returning p m (s :: ss) out v :=
  fun k vs => To.compose (step _ _) (more k vs)

theorem Returning.ret {v : Value} (read : Eval p e m v out) :
    Returning p m [.ret (some e)] out v :=
  fun _ _ => Arguments.ret read

def Guarded (p : Program) (m : Memory) (ss : List Stmt) (out : Memory) (v : Value) :=
  ∀ k vs, To p (.live (ss.map Instr.exec ++ .leave :: k) vs m)
    (.live (.jump .ret :: k) (v :: vs) out)

theorem Guarded.invoke {p : Program} {m out : Memory} {cls : String} {a : Addr} {b : Block}
    {arg : Arg} {v : Value} {ss : List Stmt} {i : Info} (d : Definition p) {barrier : Bool} {result : Ty}
    {order : List Nat} {stack vs : Stack} {k : Code}
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      result,.seq [.block ss],barrier⟩)
    (plain : isVirtual d.key = false) (object : Direct m a b cls) (live : b.phase = .live)
    (valid : arg.valid m) (phase : Object.Ordinary k) (space : m.blocks.size + arg.cost ≤ 2^31)
    (hd : gather order stack = (.ptr a :: arg.values,vs))
    (exec : Guarded p (body cls a arg m) ss (frame cls a arg out) v) :
    To p (.live (.invoke i d.key order :: k) stack m)
      (.live k (v :: vs) (padded out arg.cost)) := by
  have found := d.found
  rw [shape] at found
  refine (enter_checked (arg := arg) plain found (phase _ _) object.runtime space valid
    object.mostDerived (object.checkCall (.inl live)) object.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((exec _ _).trans ?_))
  refine To.step (u := .live (.leave :: (if barrier then .barrier :: k else k))
    (v :: vs) (frame cls a arg out)) rfl rfl ?_
  cases barrier
  · exact Library.Method.leave
  · exact Library.Method.leave.trans (Segment.one rfl rfl)

theorem Returning.invoke {d : Definition p} {v : Value} {barrier : Bool}
    {order : List Nat} {stack vs : Stack} {k : Code}
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      .int,.seq [.block ss],barrier⟩)
    (plain : isVirtual d.key = false) (h : Direct m a b cls) (live : b.phase = .live)
    (valid : arg.valid m) (phase : Object.Ordinary k) (space : m.blocks.size + arg.cost ≤ 2^31)
    (hd : gather order stack = (.ptr a :: arg.values,vs))
    (exec : Returning p (body cls a arg m) ss (body cls a arg out) v) :
    To p (.live (.invoke i d.key order :: k) stack m)
      (.live k (v :: vs) (padded out arg.cost)) := by
  apply Guarded.invoke d shape plain h live valid phase space hd
  exact fun _ _ => (exec _ _).trans (Arguments.jumpScope rfl)

theorem writeReference (h : Slot m a q g .int .live (.num n))
    (value : Eval p e (body cls c.root (.ref id a) m) (.num z) (body cls c.root (.ref id a) m)) :
    Exec p (.eval (.binary i "=" (.var j id) e)) (body cls c.root (.ref id a) m)
      (body cls c.root (.ref id a) (put m a q (.num z))) := by
  rw [← put_body h]
  exact Exec.discard (eval_assign value (Eval.var Library.Method.ref) (slot h))

/-- Independent of the layout, the names of declarations and the arity
of the expressions. An output cell can be an element of a larger block. -/
def Output (d : Definition p) (f : Member p) (c : Projection) (a : Addr) (g : Nat)
    (x n z r : Int) : Prop :=
  Indexed.Method p d.key (c.view f.layout.owner f.field.id) [.loc a] x x (.num r) 1
    (fun j => j = a.block) (fun γ => integer γ a g n) (fun γ => integer γ a g z) Certified

def OutputBody (p : Program) (cls key id : String) (x n : Int) (ss : List Stmt) (z r : Int) :=
  ∀ {m c a b t q g}, Projected c cls key m b →
    Slot m c.addr t c.generation .int .live (.num x) → Slot m a q g .int .live (.num n) →
    Returning p (body cls c.root (.ref id a) m) ss
      (body cls c.root (.ref id a) (put m a q (.num z))) (.num r)

def OutputReturn (p : Program) (cls id : String) (n : Int) (ss : List Stmt) (z r : Int) :=
  n = z ∧ ∀ {m c a q g}, Slot m a q g .int .live (.num n) →
    Returning p (body cls c (.ref id a) m) ss (body cls c (.ref id a) m) (.num r)

theorem OutputBody.assign {v : Int} (free : id ≠ "this")
    (read : Read p [(.localVar id,n),(.field key,x)] e v)
    (rest : OutputReturn p cls id v ss z r) :
    OutputBody p cls key id x n (.eval (.binary i "=" (.var j id) e) :: ss) z r := by
  intro m c a b t q g h field value
  rw [← rest.1]
  refine Returning.next (writeReference value (read _ ?_)) (rest.2 (value.after trivial))
  exact .cons (referenceRead value) (.cons (h.read field free) .empty)

theorem OutputReturn.ret {v : Int} (rest : Read p [(.localVar id,n)] e v)
    (store : n = z) (eq : v = r) :
    OutputReturn p cls id n [.ret (some e)] z r := by
  subst r
  refine ⟨store,?_⟩
  intro m c a q g live
  exact Returning.ret (rest _ (.cons ⟨a,Library.Method.ref,
    (slot live).load (by intro h; cases h)⟩ .empty))

theorem heap_retired {γ : GName} (runtime : m.constantFloor = none) (count : Nat) :
    heap γ m ⊢ heap γ (padded m count) := by
  refine heap.transport ?_ runtime
  exact fun j b hb => (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose count).trans hb

theorem Output.prove {d : Definition p} {f : Member p} {barrier : Bool}
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record f.layout.owner),false⟩,⟨id,.int,true⟩],
      .int,.seq [.block ss],barrier⟩)
    (plain : isVirtual d.key = false) (_kind : f.field.ty = .int)
    (exec : OutputBody p f.layout.owner f.field.id id x n ss z r) :
    Output d f c a g x n z r := by
  intro γ i k vs m order stack hd phase live space
  obtain ⟨b,h⟩ := live
  refine Certified.inspect (φ := (∃ t, Slot m c.addr t c.generation .int .live (.num x)) ∧
    ∃ q, Slot m a q g .int .live (.num n)) ?_ ?_
  · dsimp only [Projection.view]
    iintro ⟨W,F,X⟩
    ihave %field := Indexed.agreement $$ [$W $F]
    ihave %output := Indexed.agreement $$ [$W $X]
    ipureintro
    exact ⟨field,output⟩
  rintro ⟨⟨t,field⟩,q,output⟩
  let mid := put m a q (.num z)
  have path := Returning.invoke (d := d) (arg := .ref id a) (i := i) shape plain h.object h.live
    ⟨q,output.element⟩ phase space hd (exec h field output)
  have change : Changes m (padded mid 1) 1 (fun j => j = a.block) :=
    (Changes.write (W := fun j => j = a.block) output (.num z) rfl).trans (Changes.holes _ 1 _)
  refine Certified.lift (out := padded mid 1) (e := .value (.num r)) path ?_
  dsimp only [View.result,Projection.view]
  iintro ⟨W,F,X⟩
  imod Indexed.write output (w := .num z) trivial $$ [$W $X] with ⟨W,X⟩
  imodintro
  isplitl [W]
  · iapply heap_retired (m := mid) output.runtime 1 $$ W
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.preserve change,change⟩

open Lean Meta Elab Tactic

@[tactic cppEnter] private def enterOutput : Tactic := fun _ => withMainContext do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Output do throwUnsupportedSyntax
  evalTactic (← `(tactic| refine Output.prove rfl rfl rfl ?_))

@[tactic cppStep] private def stepOutput : Tactic := fun _ => withMainContext do
  let pending := [``OutputBody, ``OutputReturn]
  match_expr ← instantiateMVars (← getMainTarget) with
  | OutputBody _ _ _ _ _ _ ss _ _ => atStatement ss pending do
    evalTactic (← `(tactic| (apply OutputBody.assign (by decide); focus cpp_expression)))
  | OutputReturn _ _ _ _ ss _ _ => atStatement ss pending do
    evalTactic (← `(tactic| (apply OutputReturn.ret; focus cpp_expression)))
  | _ => throwUnsupportedSyntax

end Theseus.Framework
