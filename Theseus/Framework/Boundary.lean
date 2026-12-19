import Theseus.Framework.FailedMembers
import Theseus.Framework.Route

/-! Follow exception propagation to a nonthrowing boundary or a matching
handler. The check at the boundary is before State.final erases memory.
A normal response also requires live evidence of complete reclamation. -/
noncomputable section
namespace Theseus.Framework.Boundary
open Logic Iris Iris.BI
local bi (IProp CppGF)

def reason := "exception escaped a non-throwing function"

inductive Result where
  | stopped (message : String)
  | caught (answer : Int)
  deriving Repr

def Result.outcome : Result → Outcome
  | .stopped msg => .terminated msg
  | .caught n => .normal n

variable {p : Program} {s t : State} {r : Result} {m mid out : Memory}
  {k rest code : Code} {vs saved stack : Stack} {ex : ExceptionObject}
  {n z : Int} {v : Value} {i : Info} {fn : String} {e : Expr}

theorem stop (search : nextUnwind ex k = .stop why) :
    To p (.live (.propagate ex :: k) vs m) (.final (.terminated why)) := by
  refine Segment.one ?_ rfl
  change [(dispatch p (.propagate ex) k vs m).2] = _
  simp [dispatch,search]

theorem barrier :
    To p (.live (.propagate ex :: .barrier :: k) vs m) (.final (.terminated reason)) :=
  stop rfl

/-- This applies even if k contains a matching handler. Arbitrary
continuations and arbitrary frames must justify the terminal post. -/
theorem boundaryWP {w : Word} {Φ : Post} {P : Assertion}
    (allowed : P ⊢ Φ w (.terminated reason)) :
    P ⊢ wp p (.live (.propagate ex :: .barrier :: k) vs m) w Φ :=
  To.wp barrier (wp_end allowed)

def Empty (m : Memory) := m.blocks.toList.all Option.isNone = true

theorem Empty.reclaimed (h : Empty m) (j : Nat) (b : Block) :
    m.blocks[j]? ≠ some (some b) := by
  intro found
  have member : some b ∈ m.blocks.toList := List.mem_of_getElem? (by simpa using found)
  exact Bool.false_ne_true (List.all_eq_true.mp h _ member)

/-- Every caught path must reach main's return with no live blocks,
including the exception object and all automatic storage. -/
def Returned (p : Program) (s : State) (z : Int) : Prop :=
  ∃ out, To p s (.live [.jump .ret,.endCall "main" .int] [.num z] out) ∧
    out.actions = [] ∧ Empty out

theorem Returned.finish (h : Returned p s z) : To p s (.final (.normal z)) := by
  obtain ⟨_,path,quiet,_⟩ := h
  exact path.trans (Arguments.mainReturn quiet)

theorem Returned.step (path : To p s t) (h : Returned p t z) : Returned p s z := by
  obtain ⟨_,tail,quiet,empty⟩ := h
  exact ⟨_,path.trans tail,quiet,empty⟩

theorem Returned.done (quiet : m.actions = []) (empty : Empty m) (answer : n = z) :
    Returned p (.live [.jump .ret,.endCall "main" .int] [.num n] m) z := by
  subst z
  exact ⟨m,.refl,quiet,empty⟩

/-- Distinguish an exception blocked *at* the actual barrier from one
that reaches an outer handler. In both cases the claimed payload must
still be present at the live checkpoint. -/
inductive At (p : Program) (n : Int) : State → Result → Prop where
  | blocked {v : Value} {k : Code} {vs : Stack} {m : Memory} (payload : Memory.load m v = .ok (.num n)) :
      At p n (.live (.propagate ⟨.int,v⟩ :: .barrier :: k) vs m) (.stopped reason)
  | handled {v : Value} {id : String} {body : Stmt} {saved : Stack} {k : Code} {vs : Stack}
      {m : Memory} {z : Int}
      (payload : Memory.load m v = .ok (.num n))
      (response : Returned p (.live (.propagate ⟨.int,v⟩ ::
        .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs m) z) :
      At p n (.live (.propagate ⟨.int,v⟩ ::
        .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs m) (.caught z)

def Path (p : Program) (s : State) (n : Int) (r : Result) :=
  ∃ t, To p s t ∧ At p n t r

def Verified (p : Program) (n : Int) (r : Result) :=
  Path p (initial p) n r

theorem Path.step (path : To p s t) (tail : Path p t n r) : Path p s n r := by
  obtain ⟨_,next,h⟩ := tail
  exact ⟨_,path.trans next,h⟩

theorem Path.wp {P : Assertion} {w : Word} {Φ : Post} (h : Path p s n r)
    (ok : P ⊢ Φ w r.outcome) : P ⊢ Logic.wp p s w Φ := by
  obtain ⟨_,path,cut⟩ := h
  apply To.wp path
  cases cut with
  | blocked => exact boundaryWP ok
  | handled _ response => exact To.wp response.finish (wp_end ok)

theorem Verified.main {Q : Int → Prop} {T : String → Prop}
    (h : Verified p n r) (ok : allowed Q T r.outcome) :
    VerifiedMain p Q T := by
  intro γ
  apply Path.wp h
  unfold results
  iintro -
  ipureintro
  exact ok

theorem Verified.stopped {msg : String} (h : Verified p n (.stopped msg)) :
    VerifiedMain p (fun _ => False) (· = msg) :=
  h.main rfl

theorem Verified.caught (h : Verified p n (.caught z)) :
    VerifiedMain p (· = z) (fun _ => False) :=
  h.main rfl

theorem beginMain {body : Stmt}
    (entry : initial p = .live [.exec body,.endCall "main" .int] [] {})
    (proof : Path p (.live [.exec body,.endCall "main" .int] [] {}) n r) :
    Verified p n r := by unfold Verified; rw [entry]; exact proof

/-- A unary call takes its continuation from the real callee entry
including the nonthrowing flag. A mismatched or failed entry cannot
supply the required live state. -/
theorem Path.call (arg : Source.Reads p (Source.Access m) e z)
    (direct : isVirtual fn = false)
    (launch : invoke p i fn [0] (.drop :: k) (.num z :: vs) m = .live code stack out)
    (tail : Path p (.live code stack out) n r) :
    Path p (.live (.exec (.eval (.call i fn [e])) :: k) vs m) n r := by
  refine Path.step (To.step rfl rfl (Arguments.call1.trans
    ((arg m (fun _ _ fact => fact) _ _).trans (Segment.one ?_ rfl)))) tail
  change [(dispatch p (.invoke i fn [0]) (.drop :: k) (.num z :: vs) m).2] = _
  simp [dispatch,direct,launch]

theorem Path.construct {f : Param} {a : Addr}
    (reserve : startLocal f (.construct i fn [e]) k vs m =
      .live (.eval (.construct i fn [e]) :: .initLocal i f a :: k) vs mid)
    (arg : Source.Reads p (Source.Access mid) e z)
    (launch : launchCtor p i fn [0] (.initLocal i f a :: k) (.num z :: vs) mid false =
      .live code stack out)
    (tail : Path p (.live code stack out) n r) :
    Path p (.live (.exec (.decl f (.construct i fn [e])) :: k) vs m) n r :=
  Path.step (To.step (congrArg (fun s => [s]) reserve) rfl
    (To.constructOne (arg _ (fun _ _ fact => fact)) launch)) tail

theorem Path.raise (arg : Source.Reads p (Source.Access m) e z)
    (ty : e.info.ty = .int) (runtime : m.inConstant = false)
    (alloc : m.newException .int (.num z) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ (.drop :: k) = false)
    (tail : Path p (.live (.propagate ⟨.int,v⟩ :: .drop :: k) vs out) n r) :
    Path p (.live (.exec (.eval (.raise i (some e))) :: k) vs m) n r :=
  Path.step (To.step rfl rfl
    (To.raiseInt (arg _ (fun _ _ fact => fact)) ty runtime alloc allowed)) tail

theorem Path.leave (scan : nextUnwind ex k = .cleanup [.leave] rest)
    (quiet : m.actions = [])
    (tail : Path p (.live (.propagate ex :: rest) vs m.leave) n r) :
    Path p (.live (.propagate ex :: k) vs m) n r :=
  Path.step (Arguments.propagate scan quiet) tail

theorem Path.abort {a : Addr} {b : Block} {d : String}
    (broken : Failure.Aborted m a b [])
    (tail : Path p (.live (.propagate ex :: k) vs (m.finishDestruction (.loc a))) n r) :
    Path p (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m) n r :=
  Path.step (broken.resume .nil) tail

theorem Path.blocked (payload : m.load v = .ok (.num z)) (value : z = n)
    (policy : Result.stopped reason = r) :
    Path p (.live (.propagate ⟨.int,v⟩ :: .barrier :: k) vs m) n r := by
  subst n r
  exact ⟨_,.refl,.blocked payload⟩

theorem Path.handled {id : String} {body : Stmt}
    (payload : m.load v = .ok (.num z)) (value : z = n)
    (policy : Result.caught answer = r)
    (response : Returned p (.live (.propagate ⟨.int,v⟩ ::
      .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs m) answer) :
    Path p (.live (.propagate ⟨.int,v⟩ ::
      .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs m) n r := by
  subst n r
  exact ⟨_,.refl,.handled payload response⟩

end Theseus.Framework.Boundary
