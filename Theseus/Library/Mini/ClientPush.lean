import Theseus.Library.Mini.ClientNames

/-! The disabled budget permits a growth append from either a local
source or an element of the original vector. The proof uses the same
postcondition after the receiver and argument have been evaluated. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def unlimited (n : Int) : Budget := ⟨-1,-1,n⟩

theorem paid {d : Int} {b : Budget} {n : Nat} (h : Copy.Passed (unlimited d) n b) :
    b = unlimited d := by
  induction n with
  | zero => cases h; rfl
  | succ n ih => cases h with | step _ _ next => exact ih next

def Safe (k : Code) := ∀ j, escapesCleanup (Catch.object j) k = false

variable {c : Views} {g : File} {d : Owners} {z : Option Saved} {q : State}
  {m : Memory} {p : Program} {γ : GName} {k : Code} {w : Word} {Φ : Post}
  {R : Assertion} {src : Item} {n : Int} {a : Input} {pos : String} {arg : Expr}

def pushed (c : Views) (γ : GName) (m : Memory) (d : Owners) (q : State) (src : Item) (n : Int) :=
  Grow.completed c.v c.pv γ m d.site q (unlimited n) (Push.next q) (some src) 2

theorem pushRule (spec : Spec p c) (h : Frame c g d z q m)
    (input : Append.Input c.lv.borrow m d.site q src)
    (legal : (unlimited n).Legal) (full : q.size = q.cap) (space : q.size < limit)
    (ord : Object.Ordinary k) (safe : Safe k) (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Invocation γ p pushName [.ptr d.site.loc,.loc src.loc] m (c.loan γ d q (unlimited n))
      (.drop :: k) [] (pushed c γ m d q src n) := by
  have rule := spec.push (γ := γ) (k := .drop :: k) (vs := []) h.valid h.plan legal h.null
    input ord safe room
  have enough : Grow.Enough ((unlimited n).spend .allocation) (Grow.count q (some src)) :=
    ⟨.inl (by change (-1 : Int) < 0; decide),.inl (by change (-1 : Int) < 0; decide)⟩
  rw [Push.post,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq full.symm)),ite_eq_right (Nat.ne_of_lt space),
    Grow.post,ite_eq_right (by change (-1 : Int) ≠ 0; decide),ite_eq_left enough] at rule
  exact rule

def PushCont (p : Program) (c : Views) (γ : GName) (g : File) (m : Memory)
    (d : Owners) (z : Option Saved) (q : State) (src : Item) (n : Int) (k : Code)
    (R : Assertion) (w : Word) (Φ : Post) :=
  ∀ u out, Frame c g d z u out → u.plan = q.plan → u.size = q.size+1 →
    u.contents = q.contents ++ [src.value] → u.cap = Push.next q →
    out.blocks.size = m.blocks.size + (9*q.size + 26) →
    iprop(heap γ out ∗ c.loan γ d u (counted (unlimited n) q.items) ∗ R ⊢
      wp p (.live k [] out) (w ++ Grow.completedEvents (Method.padded m 2) q.items) Φ)

theorem pushResult (h : Frame c g d z q m)
    (next : PushCont p c γ g m d z q src n k R w Φ) (e : Exit) (out : Memory) (word : Word) :
    heap γ out ∗ pushed c γ m d q src n e out word ∗ R ⊢
      wp p (resume (.drop :: k) [] e out) (w ++ word) Φ := by
  unfold pushed Grow.completed
  iintro ⟨W,⟨⟨%u,%b,%facts,V⟩⟩,F⟩
  obtain ⟨rfl,rfl,_,bill,size,contents,cap,effect,live,plan⟩ := facts
  have eq : b = unlimited n := paid bill
  subst b
  have size' : u.size = q.size + 1 := size
  have after := h.grown effect live plan
  have count := effect.effect.size
  have cut : To p (.live (.drop :: k) [.unit] out) (.live k [] out) := Segment.one rfl rfl
  have tail := next u out after effect.shared size' contents cap (by omega)
  unfold Views.loan at tail
  simp only [resume]
  iapply cut.wp tail $$ [$W $V $F]

theorem pushLocal (spec : Spec p c) (ok : Valid g a) (h : Frame c g d z q m)
    (input : Append.Input c.lv.borrow m d.site q src)
    (source : Eval p arg m (.loc src.loc) m) (legal : (unlimited n).Legal)
    (full : q.size = q.cap) (space : q.size < limit) (ord : Object.Ordinary k)
    (safe : Safe k) (room : m.blocks.size+9*q.size+26 ≤ 2^31)
    (next : PushCont p c γ g m d z q src n k R w Φ) :
    heap γ m ∗ c.loan γ d q (unlimited n) ∗ R ⊢
      wp p (.live (.exec (modify g.vector pushName pos arg) :: k) [] m) w Φ := by
  have call := pushRule (γ := γ) spec h input legal full space ord safe room
  have start : To p (.live (.exec (modify g.vector pushName pos arg) :: k) [] m)
      (.live (.eval (.call (value .void pos) pushName [mutable g.vector pos,arg]) :: .drop :: k) [] m) :=
    Segment.one rfl rfl
  apply start.wp
  exact call.unary (h.receiver ok) source w Φ R (pushResult h next)

end Theseus.Library.Mini.Caller
