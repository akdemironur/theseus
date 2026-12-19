import Theseus.Library.Queue.Contract

/-! A client rule for an arbitrary finite stream of invocations. Each
call leaves its actual return value on the operand stack. A pop also
loads the caller's output cell, including after a failed pop. The
pending expressions execute under the real all-orders semantics. -/
noncomputable section
namespace Theseus.Library.Queue.Trace
open Logic Logic.Indexed Fifo Iris Iris.BI
local bi (IProp CppGF)

abbrev Op := Request Int
abbrev Reply := Answer Int

def cost : Op → Nat
  | .push _ => 2
  | .pop _ | .size => 1

def budget (ops : List Op) := (ops.map cost).sum

def record (vs : Stack) : Reply → Stack
  | .pushed b => boolean b :: vs
  | .popped b x => .num x :: boolean b :: vs
  | .size n => .num n :: vs

def current (old : Int) : Reply → Int
  | .popped _ x => x
  | _ => old

def allowed (old : Int) : Op → Prop
  | .push x => Fits x
  | .pop x => x = old
  | .size => True

def Legal (n : Nat) : List Int → Int → List Op → Prop
  | _, _, [] => True
  | xs, old, op :: ops =>
    let r := Fifo.step n xs op
    allowed old op ∧ Legal n r.2 (current old r.1) ops

/-- The caller chooses the actual source expressions. They have to
designate the same receiver and output while the caller's scopes are
retained. Each inserted value must evaluate to the promised integer. -/
structure Inputs (p : Program) (V : View) (s : Site) (n : Nat) (a : Addr) (sc : List Scope) where
  self : Expr
  ref : Expr
  arg : Int → Expr
  info : Op → Info
  read : Info
  selfEval : ∀ m, V.live s n m → m.scopes = sc → Eval p self m (.ptr s.loc) m
  refEval : ∀ m, V.live s n m → m.scopes = sc → Eval p ref m (.loc a) m
  argEval : ∀ m x, V.live s n m → m.scopes = sc → Fits x → Eval p (arg x) m (.num x) m

variable {p : Program} {V : View} {s : Site} {n g h : Nat} {a : Addr} {sc : List Scope}
  {m : Memory} {γ : GName} {k : Code} {vs : Stack} {w : Word} {Φ : Post}
  {R : Assertion} {xs : List Int} {old : Int} {op : Op} {ops : List Op}

def Inputs.code (d : Inputs p V s n a sc) (op : Op) : Code :=
  match op with
  | .push x => [.eval (.call (d.info op) pushName [d.self,d.arg x])]
  | .pop _ => [.eval (.call (d.info op) popName [d.self,d.ref]),
               .eval (.cast d.read "LValueToRValue" d.ref)]
  | .size => [.eval (.call (d.info op) sizeName [d.self])]

def area (s : Site) (a : Addr) (j : Nat) :=
  s.ownsBlock j ∨ j = s.base.block ∨ j = a.block

theorem ordinary (d : Inputs p V s n a sc) (ok : Object.Ordinary k) (ops : List Op) :
    Object.Ordinary (ops.flatMap d.code ++ k) := by
  induction ops with
  | nil => exact ok
  | cons op _ ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases op <;> exact ih

private theorem invoke (spec : Spec p V) (d : Inputs p V s n a sc)
    (live : V.live s n m) (scope : m.scopes = sc) (outside : s.outside a)
    (ok : Object.Ordinary k) (legal : allowed old op)
    (room : m.blocks.size + cost op ≤ 2^31)
    (next : ∀ out, V.live s n out → Changes m out (cost op) (area s a) →
      let r := Fifo.step n xs op
      iprop(heap γ out ∗ V.own s g n γ r.2 ∗ output a h (current old r.1) γ ∗ R ⊢
        wp p (.live k (record vs r.1) out) w Φ)) :
    heap γ m ∗ V.own s g n γ xs ∗ output a h old γ ∗ R ⊢
      wp p (.live (d.code op ++ k) vs m) w Φ := by
  have receiver := d.selfEval m live scope
  cases op with
  | size =>
    have rule := (spec.size s g n xs).nullary (γ := γ) (vs := vs) (i := d.info .size)
      receiver ok live room
    simp only [Inputs.code,List.cons_append,List.nil_append,Fifo.step,current,record] at next ⊢
    iintro ⟨W,H,F⟩
    iapply rule.use (R := iprop(output a h old γ ∗ R)) (fun out l ch => by
      simp only [View.obj] at l ⊢
      iintro ⟨W,H,-,F⟩
      iapply next out l (ch.widen (fun _ f => f.elim)) $$ [$W $H $F])
    dsimp only [View.obj,unitR]
    iframe
  | push x =>
    have rule := (spec.push s g n xs x legal).unary (γ := γ) (vs := vs) (i := d.info (.push x))
      receiver (d.argEval m x live scope legal) ok live room
    have eq : Fifo.step n xs (.push x) =
        (.pushed (decide (xs.length < n)), pushes n xs x) := by
      by_cases lt : xs.length < n <;> simp [Fifo.step,pushes,lt]
    simp only [Inputs.code,List.cons_append,List.nil_append,eq,current,record] at next ⊢
    iintro ⟨W,H,F⟩
    iapply rule.use (R := iprop(output a h old γ ∗ R)) (fun out l ch => by
      dsimp only [View.obj]
      iintro ⟨W,H,-,F⟩
      iapply next out l (ch.widen (fun _ h => h.2.imp_right Or.inl)) $$ [$W $H $F])
    dsimp only [View.obj,unitR]
    iframe
  | pop x =>
    change x = old at legal
    subst x
    have eq : Fifo.step n xs (.pop old) =
        (.popped (!xs.isEmpty) (popped xs old), xs.tail) := by cases xs <;> rfl
    simp only [Inputs.code,List.cons_append,List.nil_append,eq,current,record] at next ⊢
    let tail := Instr.eval (.cast d.read "LValueToRValue" d.ref) :: k
    have rule := (spec.pop s g n xs a h old outside).unary
      (γ := γ) (vs := vs) (i := d.info (.pop old)) (k := tail)
      receiver (d.refEval _ live scope) ok live room
    refine rule.use (R := R) ?_
    intro out l ch
    have step := ch.widen (V := area s a) (fun _ h => h.2.imp_right Or.inr)
    have cont := next out l step
    dsimp only [View.obj,tail,output] at cont ⊢
    iintro ⟨W,H,A,F⟩
    ihave %cell := Indexed.agreement $$ [$W $A]
    obtain ⟨b,slot⟩ := cell
    have read := Indexed.eval_read (i := d.read) (d.refEval _ l (ch.scopes.trans scope))
      slot (by intro eq; cases eq)
    iapply (read _ _).wp cont $$ [$W $H $A $F]

/-- The whole reply list is observed on the operand stack. In particular
the output after *each* pop is checked by a physical load. All caller
resources are threaded through an arbitrary legal number of calls. -/
theorem run (spec : Spec p V) (d : Inputs p V s n a sc)
    (live : V.live s n m) (scope : m.scopes = sc) (outside : s.outside a)
    (ok : Object.Ordinary k) (legal : Legal n xs old ops)
    (room : m.blocks.size + budget ops ≤ 2^31)
    (next : ∀ out, V.live s n out → Changes m out (budget ops) (area s a) →
      let result := history (Fifo.step n) xs ops
      iprop(heap γ out ∗ V.own s g n γ result.2 ∗ output a h (result.1.foldl current old) γ ∗ R ⊢
        wp p (.live k (result.1.foldl record vs) out) w Φ)) :
    heap γ m ∗ V.own s g n γ xs ∗ output a h old γ ∗ R ⊢
      wp p (.live (ops.flatMap d.code ++ k) vs m) w Φ := by
  induction ops generalizing xs old m vs with
  | nil => exact next m live (Changes.refl m _)
  | cons op ops ih =>
    rw [List.flatMap_cons,List.append_assoc]
    have add : budget (op :: ops) = cost op + budget ops := by simp [budget]
    rw [add] at room next
    rw [Legal] at legal
    refine invoke spec d live scope outside (ordinary d ok ops) legal.1 (by omega) ?_
    intro mid l step
    refine ih l (step.scopes.trans scope) legal.2 (by rw [step.size]; omega) ?_
    intro out l' more
    simpa only [history,List.foldl_cons] using next out l' (step.trans more)

end Theseus.Library.Queue.Trace
