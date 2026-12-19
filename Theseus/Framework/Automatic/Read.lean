import Theseus.Framework.Automatic.Finish
import Theseus.Logic.PointerTest

/-! Atomic observations through opaque operations. The second operand of
a comparison is pure in every runtime memory. Both schedules invoke the first
operand with its own stack and continuation. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {m : Memory} {rest : List Scope}
  {xs ys : List α} {n cost j : Nat} {i l : Info} {e r : Expr} {ss : List Stmt}
  {x : Int} {γ : GName} {vs : Stack} {k : Code} {a : Addr}
  {v w z : Value} {op : String} {b : Bool} {yes no : Stmt} {last : End}

theorem Run.skip (tail : Run L p last xs n ss x) : Run L p last xs n (.skip :: ss) x := by
  intro γ Q m final h
  exact (Exec.skip _ _).wp (tail γ Q m final h)

theorem Run.branch (test : Expression L p xs n e (boolean b) ys cost)
    (tail : Run L p last ys (n+cost) ((if b then yes else no) :: ss) x) :
    Run L p last xs n (.branch e yes no :: ss) x := by
  intro γ Q m final h
  let k := ss.map Instr.exec ++ last.suffix
  let next := Instr.choose e.info [.exec yes] [.exec no] :: k
  have go : To p (.live (.exec (.branch e yes no) :: k) [] m)
      (.live (.eval e :: next) [] m) := Segment.one rfl rfl
  apply go.wp
  refine (test γ next [] h (fun _ _ => last.ordinary ss _ _)).use ?_
  intro exit out ev
  unfold result
  iintro ⟨W,%facts,A⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  have choose : To p (.live next [boolean b] out)
      (.live (.exec (if b then yes else no) :: k) [] out) := by
    cases b <;> exact Segment.one rfl rfl
  simp only [resume,List.nil_append]
  iapply choose.wp (tail γ Q out final after) $$ [$W $A]

def incoming (p : Program) (i : Info) (op : String) (a b : Expr) (m : Memory) (k : Code) (vs : Stack) :=
  CoreLife.outgoing p (.live (.eval (.binary i op a b) :: k) vs m)

def both (i : Info) (op : String) (a b : Expr) (m : Memory) (k : Code) (vs : Stack) : List State :=
  [.live (.eval a :: .eval b :: .binary i op false :: k) vs m,
   .live (.eval b :: .eval a :: .binary i op true :: k) vs m]

def compute (L : Ledger α) (p : Program) (ys : List α) (count : Nat)
    (i : Info) (op : String) (v w z : Value) :=
  ∀ {m rest}, Frame L ys rest count m → ∀ (k : Code) (vs : Stack) (rev : Bool),
    To p (.live (.binary i op rev :: k) (if rev then v :: w :: vs else w :: v :: vs) m)
      (.live k (z :: vs) m)

def Silent (p : Program) (r : Expr) (w : Value) :=
  ∀ m : Memory, m.constantFloor = none → Eval p r m w m

theorem Expression.ordered (left : Expression L p xs n e v ys cost) (right : Silent p r w)
    (plan : incoming p i op e r = both i op e r) (value : compute L p ys (n+cost) i op v w z) :
    Expression L p xs n (.binary i op e r) z ys cost := by
  intro m rest γ k vs h ordinary hist Q R next
  apply wp_next
  intro t step
  have mem := CoreLife.mem_outgoing.mpr step
  rw [show CoreLife.outgoing _ _ = _ from congrFun (congrFun (congrFun plan m) k) vs] at mem
  simp only [both,List.mem_cons,List.not_mem_nil,or_false] at mem
  have finish : ∀ K stack, Object.Ordinary K →
      (∀ out, Frame L ys rest (n+cost) out →
        To p (.live K (v :: stack) out) (.live k (z :: vs) out)) →
      iprop(heap γ m ∗ L.resources γ xs ∗ R ⊢ wp p (.live (.eval e :: K) stack m) hist Q) := by
    intro K stack ord suffix
    apply left γ K stack h ord hist Q R
    intro exit out ev
    unfold result
    iintro ⟨W,⟨%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,after⟩ := facts
    have done := next (.value z) out []
    simp only [resume,List.append_nil] at done ⊢
    iapply (suffix out after).wp done
    unfold result
    iframe W A F
    ipureintro
    exact ⟨rfl,rfl,after⟩
  rcases mem with rfl|rfl <;> simp only [RollbackTrace.observe,List.append_nil]
  · exact finish _ _ (fun _ _ => ordinary _ _) (fun _ ok =>
      (right _ ok.runtime _ _).trans (value ok k vs false))
  · apply To.wp (right _ h.runtime _ _)
    exact finish _ _ (fun _ _ => ordinary _ _) (fun _ ok => value ok k vs true)

theorem Expression.binary (left : Expression L p xs n e v ys cost) (right : ∀ m, Eval p r m w m)
    (plan : incoming p i op e r = both i op e r) (value : compute L p ys (n+cost) i op v w z) :
    Expression L p xs n (.binary i op e r) z ys cost :=
  left.ordered (fun m _ => right m) plan value

theorem computeAdd {y : Int} (ty : i.ty = .int) (room : Fits (x + y)) :
    compute L p ys n i "+" (.num x) (.num y) (.num (x+y)) := by
  intro m rest ok k vs rev
  have sum : binaryOp m i.ty "+" (.num x) (.num y) = .ok (m,.num (x+y)) := by
    rw [ty]
    change (arithmetic .int (x+y)).bind (fun v => Except.ok (m,v)) = _
    rw [arithmetic_int room]
    rfl
  cases rev <;> refine Segment.one ?_ rfl
  · change [applyBinary i "+" false k (.num y :: .num x :: vs) m] = _
    simp [applyBinary,operands,sum]
  · change [applyBinary i "+" true k (.num x :: .num y :: vs) m] = _
    simp [applyBinary,operands,sum]

theorem compareNull (ty : i.ty = .bool) :
    compute L p ys n i "!=" (.ptr ⟨j,0⟩) (.ptr .null) (boolean (j != 0)) := by
  intro m rest h k vs rev
  have op := (compare_null (j := j) h.zero).2
  have specified := null_specified ⟨j,0⟩ h.zero
  refine Segment.one ?_ ?_
  · cases rev
    · change [applyBinary i "!=" false k (.ptr .null :: .ptr ⟨j,0⟩ :: vs) m] ++
        (if true && m.unspecifiedEq .null ⟨j,0⟩ then
          [.live k (boolean false :: vs) m] else []) = _
      simp [applyBinary,operands,ty,specified.2,op]
    · change [applyBinary i "!=" true k (.ptr ⟨j,0⟩ :: .ptr .null :: vs) m] ++
        (if true && m.unspecifiedEq ⟨j,0⟩ .null then
          [.live k (boolean false :: vs) m] else []) = _
      simp [applyBinary,operands,ty,specified.1,op]
  · cases rev <;> rfl

theorem Expression.deref (ptr : Expression L p xs n e (.ptr a) ys cost)
    (load : ∀ {out rest γ}, Frame L ys rest (n+cost) out →
      iprop(heap γ out ∗ L.resources γ ys ⊢
        ⌜out.designate (.ptr a) = .ok (.loc a) ∧ out.load (.loc a) = .ok v⌝)) :
    Expression L p xs n (.cast i "LValueToRValue" (.unary l "*" false e)) v ys cost := by
  intro m rest γ k vs h ordinary hist Q R next
  let K := Instr.unary l "*" false :: .cast i "LValueToRValue" :: k
  have prefixPath : To p
      (.live (.eval (.cast i "LValueToRValue" (.unary l "*" false e)) :: k) vs m)
      (.live (.eval e :: K) vs m) := To.step rfl rfl (Segment.one rfl rfl)
  apply prefixPath.wp
  apply ptr γ K vs h (fun _ _ => ordinary _ _) hist Q R
  intro exit out ev
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  ihave %ok := load after $$ [$W $A]
  have read : To p (.live K (.ptr a :: vs) out) (.live k (v :: vs) out) := by
    refine To.step (u := .live (.cast i "LValueToRValue" :: k) (.loc a :: vs) out)
      ?_ rfl (Segment.one ?_ rfl)
    · change [applyUnary _ "*" false _ _ _] = _
      simp [applyUnary,pop,unaryOp,ok.1,Theseus.checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · change [applyCast _ "LValueToRValue" _ _ _] = _
      simp [applyCast,castValue,ok.2,pop,Theseus.checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have done := next (.value v) out []
  simp only [resume,List.append_nil] at done ⊢
  iapply read.wp done
  unfold result
  iframe W A F
  ipureintro
  exact ⟨rfl,rfl,after⟩

end Theseus.Framework.Automatic
