import Theseus.Framework.Select
import Theseus.Logic.SourceMode

/-! A reference write with an exact caller-visible store. The input can be
backed by a fill value or any sparse cell map. Prove the first actual write
before using the updated store. No equality between the initial memory and
one reconstructed from the old value is required. -/
namespace Theseus.Framework
open Logic Logic.Source

/-- Both the result and the new referent value can depend on the input. -/
def Write (p : Program) (name : String) (n z r : Int) : Prop :=
  ∀ i k vs m a b, HasInt m a b n →
    To p (.live (.invoke i (refName name) [0] :: k) (.loc a :: vs) m)
      (.live k (.num r :: vs) (putInt m a b z))

/-- Enter with the reference live and perform exactly the specified update. -/
def WriteBody (p : Program) (id : String) (n : Int) (ss : List Stmt) (z r : Int) : Prop :=
  ∀ {m a b}, HasInt m a b n → m.lookup id = .ok (.loc a) → ∀ k vs,
    To p (.live (ss.map Instr.exec ++ k) vs m)
      (.live (.jump .ret :: k) (.num r :: vs) (putInt m a b z))

/-- A write has happened. The return must preserve this exact memory. -/
def WriteReturn (p : Program) (id : String) (n : Int) (ss : List Stmt) (z r : Int) : Prop :=
  n = z ∧ ∀ {m a b}, HasInt m a b n → m.lookup id = .ok (.loc a) → ∀ k vs,
    To p (.live (ss.map Instr.exec ++ k) vs m)
      (.live (.jump .ret :: k) (.num r :: vs) m)

def Store (p : Program) (id : String) (n : Int) (s : Stmt) (z : Int) : Prop :=
  ∀ {m a b}, HasInt m a b n → m.lookup id = .ok (.loc a) → Exec p s m (putInt m a b z)

variable {p : Program} {id name : String} {n x y z r : Int}
  {ss : List Stmt} {s yes no : Stmt} {e : Expr} {i j : Info}

private theorem access {m : Memory} {a : Addr} {b : Block}
    (h : HasInt m a b n) (get : m.lookup id = .ok (.loc a)) :
    ∀ u v, single id n u v → Access m u v := by
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨a,get,h.load⟩

theorem Store.assign (rhs : Reads p (single id n) e x) :
    Store p id n (.eval (.binary i "=" (.var j id) e)) x :=
  fun h get => Exec.discard (Eval.assign (rhs _ (access h get)) (Eval.var get) h)

theorem Store.inc {post : Bool} (ty : i.ty = .int) (bound : Fits (n+1)) :
    Store p id n (.eval (.unary i "++" post (.var j id))) (n+1) := by
  intro m a b h get
  cases post
  · exact Exec.discard (Eval.preinc (Eval.var get) ty h.modifiable h.load bound (h.write _))
  · exact Exec.discard (Eval.postinc (Eval.var get) ty h.modifiable h.load bound (h.write _))

theorem Store.dec {post : Bool} (ty : i.ty = .int) (bound : Fits (n-1)) :
    Store p id n (.eval (.unary i "--" post (.var j id))) (n-1) :=
  fun h get => Exec.discard (Eval.dec (Eval.var get) ty h.modifiable h.load bound (h.write _))

theorem Store.block (step : Store p id n s x) : Store p id n (.block [s]) x := by
  intro m a b h get k vs
  have live : HasInt m.enter a b n :=
    ⟨h.nz,h.idx,h.present,h.ty,h.size,h.live,h.scalar,h.cells,h.runtime⟩
  refine To.compose Arguments.block ?_
  exact (step live get _ _).trans (Arguments.leave rfl)

theorem WriteBody.next (step : Store p id n s x) (rest : WriteReturn p id x ss z r) :
    WriteBody p id n (s :: ss) z r := by
  intro m a b h get k vs
  rw [← rest.1]
  exact To.compose (step h get _ _) (rest.2 (h.put x) get k vs)

theorem WriteReturn.ret (read : Reads p (single id x) e y) (store : x = z) (result : y = r) :
    WriteReturn p id x [.ret (some e)] z r := by
  subst r
  exact ⟨store, fun h get _ _ => Arguments.ret (read _ (access h get))⟩

theorem WriteBody.preinc {cast : Info} (ty : i.ty = .int) (bound : Fits (n+1))
    (store : n+1 = z) (result : n+1 = r) :
    WriteBody p id n [.ret (some (.cast cast "LValueToRValue"
      (.unary i "++" false (.var j id))))] z r := by
  subst z r
  intro m a b h get k vs
  exact Arguments.ret (Eval.load
    (Eval.preinc (Eval.var get) ty h.modifiable h.load bound (h.write _)) (h.put _))

theorem WriteBody.postinc (ty : i.ty = .int) (bound : Fits (n+1))
    (store : n+1 = z) (result : n = r) :
    WriteBody p id n [.ret (some (.unary i "++" true (.var j id)))] z r := by
  subst z r
  exact fun h get _ _ => Arguments.ret
    (Eval.postinc (Eval.var get) ty h.modifiable h.load bound (h.write _))

theorem WriteBody.branch {P : Prop} (test : Test p (single id n) e P)
    (hit : P → WriteBody p id n (yes :: ss) z r)
    (miss : ¬P → WriteBody p id n (no :: ss) z r) :
    WriteBody p id n (.branch e yes no :: ss) z r := by
  classical
  intro m a b h get k vs
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  refine To.step (u := .live (.eval e :: choice :: (ss.map Instr.exec ++ k)) vs m) rfl rfl ?_
  refine To.compose (test m (access h get) (inferInstance : Decidable P) _ _) ?_
  by_cases path : P
  · rw [decide_eq_true path]
    exact To.compose (To.choose (b := true) rfl) (hit path h get k vs)
  · rw [decide_eq_false path]
    exact To.compose (To.choose (b := false) rfl) (miss path h get k vs)

theorem Definition.write (d : Definition p) (key : d.key = refName name)
    (shape : d.fn = ⟨refName name,[⟨id,.int,true⟩],.int,.block ss,false⟩)
    (free : id ≠ "this") (direct : isVirtual (refName name) = false)
    (body : WriteBody p id n ss z r) : Write p name n z r := by
  have lookup := d.found
  rw [key, shape] at lookup
  intro i k vs m a b h
  refine To.compose (ref_entry lookup free direct h i k vs) ?_
  refine To.compose Arguments.block ?_
  refine To.compose (body (h.bindRef id) (lookup_ref m id a) _ _) ?_
  refine To.compose (Arguments.jumpScope rfl) ?_
  refine To.step (u := .live (.leave :: k) (.num r :: vs) (bindRef (putInt m a b z) id a)) rfl rfl ?_
  exact To.leave (m := bindRef (putInt m a b z) id a) rfl

open Iris Iris.BI
local bi (IProp CppGF)

/-- Lift exact execution to a call consuming and restoring the same point. -/
theorem Write.spec (body : Write p name n z r) (γ : GName) (i : Info)
    (k : Code) (vs : Stack) (m : Memory) (a : Addr) (g : Nat) :
    Call γ p i (refName name) [0] (.loc a :: vs) m (point γ a g n) k vs
      (refPost γ a g m n z r) := by
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,h,rfl⟩
  refine Triple.lift (e := .value (.num r)) (m' := putInt m a b z) (v := [])
    (body i k vs m a b h) ?_
  unfold refPost
  iintro H
  imod write_point h z $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,⟨b,h,rfl⟩,rfl⟩

macro "cpp_write_step" : tactic =>
  `(tactic| first
    | apply WriteBody.preinc rfl
    | apply WriteBody.postinc rfl
    | (apply WriteReturn.ret; focus cpp_read)
    | (apply WriteBody.next
       focus
         try apply Store.block
         first
           | apply Store.inc rfl
           | apply Store.dec rfl
           | (apply Store.assign; cpp_read))
    | (apply WriteBody.branch
       focus
         first
           | apply Test.lt ⟨rfl,rfl,rfl⟩
           | apply Test.gt ⟨rfl,rfl,rfl⟩
           | apply Test.le ⟨rfl,rfl,rfl⟩
           | apply Test.ge ⟨rfl,rfl,rfl⟩
         all_goals cpp_read
       all_goals try intro path))

end Theseus.Framework
