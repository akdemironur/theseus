import Theseus.Logic.SourceMode
import Theseus.Logic.Start

/-! A declaration spine for scalar main functions. Each literal
declaration gets a handle. The call uses the address actually bound to
the argument and checks any selected frame against the current store.
The caller has no issued tokens until this boundary. -/

noncomputable section
namespace Theseus.Logic.Source
open Iris Iris.BI
local bi (IProp CppGF)

structure Local where
  addr : Addr
  value : Int

def code (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

def Main (p : Program) (m : Memory) (ss : List Stmt) (answer : Int) : Prop :=
  ∀ γ, world γ {} ⊢ wp p (.live (code ss) [] m) [] (results (· = answer) (fun _ => False))

def Finish (p : Program) (m : Memory) (ss : List Stmt) (answer : Int) : Prop :=
  To p (.live (code ss) [] m) (.final (.normal answer))

variable {p : Program} {id name x : String} {i j : Info} {m mid out dest : Memory}
  {a d : Addr} {n y z r answer : Int} {ss : List Stmt} {b c : Block} {e : Expr}

theorem Main.begin
    (entry : initial p = .live [.exec (.block ss), .endCall "main" .int] [] {})
    (body : Main p (Memory.enter {}) ss answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  exact To.wp Arguments.block (body γ)

theorem Main.declare
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,a))
    (init : mid.initScalar a (literal i n) = .ok out)
    (rest : let _loc : Local := ⟨a,n⟩; Main p out ss answer) :
    Main p m (.seq [.decl ⟨id,.int,false⟩ (.lit i n)] :: ss) answer :=
  fun γ => To.wp (To.compose Arguments.seq (Arguments.declLit reserve init)) (rest γ)

theorem Finish.ret (read : Reads p (Access m) e z) (eq : z = answer)
    (empty : m.actions = []) (outer : m.leave.actions = []) :
    Finish p m [.ret (some e)] answer := by
  subst answer
  exact To.compose (Arguments.ret (read m (fun _ _ h => h)))
    (To.compose (Arguments.jumpScope empty) (Arguments.mainReturn outer))

theorem Finish.declare
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,a))
    (init : mid.initScalar a (literal i n) = .ok out)
    (rest : Finish p out ss answer) :
    Finish p m (.seq [.decl ⟨id,.int,false⟩ (.lit i n)] :: ss) answer :=
  To.compose Arguments.seq (To.compose (Arguments.declLit reserve init) rest)

theorem Finish.wp {P : Assertion} (h : Finish p m ss answer) :
    P ⊢ Logic.wp p (.live (code ss) [] m) [] (results (· = answer) (fun _ => False)) := by
  apply To.wp h
  apply wp_end
  unfold results
  iintro -
  ipureintro
  rfl

theorem Main.finish (h : Finish p m ss answer) : Main p m ss answer := fun _ => h.wp

private def atCall (i : Info) (id : String) (d : Addr) (ss : List Stmt) : Code :=
  .initLocal i ⟨id,.int,false⟩ d :: code ss

private theorem argument
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a)) :
    To p (.live (code (.seq [.decl ⟨id,.int,false⟩
      (.call i (refName name) [.var j x])] :: ss)) [] m)
      (.live (.invoke i (refName name) [0] :: atCall i id d ss) [.loc a] mid) :=
  To.compose Arguments.seq (To.compose (Arguments.declCall reserve)
    (To.compose Arguments.call1 (Eval.var arg _ _)))

/-- Package a known integer as the user's assertion before framing it,
and recover the integer when the callee releases the frame. -/
def Represents (P : GName → Addr → Nat → Int → Assertion) (n : Int) : Prop :=
  ∀ γ a g, (point γ a g n ⊢ P γ a g n) ∧ (P γ a g n ⊢ point γ a g n)

theorem point_represents (v : Int) : Represents point v :=
  fun _ _ _ => ⟨.rfl, .rfl⟩

/-- Successful initialization can only affect a reserved slot. -/
theorem init_world {γ : GName} (init : m.initScalar d (.num r) = .ok dest) :
    world γ m ⊢ world γ dest := by
  apply world.transport
  intro j b n live
  obtain ⟨reserved,_,sc,_,_,_,_,same⟩ := Memory.initScalar_effect init
  have ne : j ≠ d.block := by
    intro eq
    rw [← eq] at reserved
    have nz : j ≠ 0 := live.nz
    have slot : m.blocks[j]? = some (some b) := live.present
    simp [Memory.phaseAt,nz,slot,live.live] at reserved
  exact live.transport (same _ ne) (by unfold Memory.constantFloor; rw [sc]; exact live.runtime)

/-- Keep the predicate abstract across calls and expose its physical
consequence only when the caller needs to load the framed local. -/
structure Kept where
  resource : GName → Assertion
  fact : Memory → Prop
  recover : ∀ γ m, world γ m ∗ resource γ ⊢ ⌜fact m⌝

def Kept.empty : Kept where
  resource := fun _ => iprop(emp)
  fact := fun _ => True
  recover := by intro γ m; iintro -; ipureintro; trivial

def Kept.localInt (F : Local) (g : Nat)
    {P : GName → Addr → Nat → Int → Assertion} (rep : Represents P F.value) : Kept where
  resource := fun γ => P γ F.addr g F.value
  fact := fun m => ∃ cell, HasInt m F.addr cell F.value ∧ cell.generation = g
  recover := by
    intro γ m
    iintro ⟨W,H⟩
    ihave X := (rep γ F.addr g).2 $$ H
    iapply agreement γ m F.addr g F.value $$ [$W $X]

/-- The same ghost name and lifetime pass from one invocation to the
next, even when the second invocation uses a different contract. -/
def Resume (p : Program) (m : Memory) (a : Addr) (g : Nat) (n : Int) (F : Kept)
    (ss : List Stmt) (answer : Int) : Prop :=
  ∀ γ, world γ m ∗ point γ a g n ∗ F.resource γ ⊢
    wp p (.live (code ss) [] m) [] (results (· = answer) (fun _ => False))

variable {F : Kept} {g : Nat}

theorem Resume.finish (rest : F.fact m → Finish p m ss answer) :
    Resume p m a g n F ss answer := by
  intro γ
  iintro ⟨W,X,H⟩
  ihave %fact := F.recover γ m $$ [$W $H]
  iapply (rest fact).wp (P := iprop(world γ m)) $$ W

theorem Reads.kept {cgen : Nat} (ok : ∃ cell, HasInt m a cell n ∧ cell.generation = cgen)
    (lookup : m.lookup id = .ok (.loc a)) :
    Reads p (Access m) (.cast i "LValueToRValue" (.var j id)) n := by
  obtain ⟨_,live,_⟩ := ok
  exact Reads.localInt lookup live.load

private theorem invoke_ref (spec : RefSpec p name n z r)
    (live : HasInt mid a b n)
    (shape : b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n))
    (init : (putInt mid a b z).initScalar d (.num r) = .ok dest)
    (rest : Resume p dest a b.generation z F ss answer) (γ : GName) :
    world γ mid ∗ point γ a b.generation n ∗ F.resource γ ⊢
    wp p (.live (.invoke i (refName name) [0] :: atCall i id d ss) [.loc a] mid) []
      (results (· = answer) (fun _ => False)) := by
  cpp_call (spec γ i _ [] mid a _ (live.canonical shape)) with (F.resource γ)
  intro exit store events
  unfold refPost
  iintro ⟨W,⟨%fact,X⟩,R⟩
  obtain ⟨rfl,⟨block,hx,rfl⟩,rfl⟩ := fact
  have heq := hx.unique live
  subst block
  simp only [resume, List.nil_append, atCall]
  ihave W := init_world init $$ W
  iapply To.wp (Arguments.initInt (i := i) (id := id) init) (rest γ) $$ [$W $X $R]

theorem Main.call (spec : RefSpec p name n z r)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (shape : b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n))
    (init : (putInt mid a b z).initScalar d (.num r) = .ok dest)
    (rest : Resume p dest a b.generation z Kept.empty ss answer) :
    Main p m (.seq [.decl ⟨id,.int,false⟩ (.call i (refName name) [.var j x])] :: ss) answer := by
  intro γ
  apply To.wp (argument reserve arg)
  refine (start_one live).trans ((bupd_mono ?_).trans wp_update)
  iintro ⟨W,X⟩
  iapply invoke_ref (i := i) (id := id) spec live shape init rest γ
  iframe
  exact .rfl

theorem Main.callFrame (spec : RefSpec p name n z r) (localVar : Local)
    {P : GName → Addr → Nat → Int → Assertion} (rep : Represents P localVar.value)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (shape : b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n))
    (framed : HasInt mid localVar.addr c localVar.value)
    (ne : a.block ≠ localVar.addr.block)
    (init : (putInt mid a b z).initScalar d (.num r) = .ok dest)
    (rest : Resume p dest a b.generation z (Kept.localInt localVar c.generation rep) ss answer) :
    Main p m (.seq [.decl ⟨id,.int,false⟩ (.call i (refName name) [.var j x])] :: ss) answer := by
  intro γ
  apply To.wp (argument reserve arg)
  refine (start_two live framed ne).trans ((bupd_mono ?_).trans wp_update)
  iintro ⟨W,X,H⟩
  ihave R := (rep γ localVar.addr c.generation).1 $$ H
  iapply invoke_ref (i := i) (id := id) spec live shape init rest γ
  iframe W X
  simp only [Kept.localInt]
  iexact R

theorem Resume.call {v : Int} (spec : RefSpec p name v z r) (value : n = v)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (runtime : mid.constantFloor = none)
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (same : b.generation = g)
    (shape : b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n))
    (init : (putInt mid a b z).initScalar d (.num r) = .ok dest)
    (rest : Resume p dest a g z F ss answer) :
    Resume p m a g n F (.seq [.decl ⟨id,.int,false⟩
      (.call i (refName name) [.var j x])] :: ss) answer := by
  subst v g
  intro γ
  apply To.wp (argument reserve arg)
  have keep : world γ m ⊢ world γ mid := by
    apply world.transport
    intro j b n h
    exact h.transport (Memory.reserveLocal_preserves reserve h.bound) runtime
  iintro ⟨W,X,R⟩
  ihave W := keep $$ W
  iapply invoke_ref (i := i) (id := id) spec live shape init rest γ $$ [$W $X $R]

end Theseus.Logic.Source
