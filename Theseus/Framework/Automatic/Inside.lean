import Theseus.Framework.Automatic.Nested
import Theseus.Framework.Automatic.Read

/-! Compose an observation in one empty inner lexical scope.
    The store behind that scope is an output, never the original input. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {n cost d : Nat} {xs ys : List α}
  {e : Expr} {a : Addr} {v : Value} {i l : Info} {ss : List Stmt} {x z : Int}

def insideResult (L : Ledger α) (ys : List α) (rest : List Scope) (n : Nat)
    (γ : GName) (v : Value) : Ensures := fun exit actual events =>
  iprop(⌜exit = .value v ∧ events = [] ∧
    ∃ out : Memory, actual = out.enter ∧ Frame L ys rest n out⌝ ∗ L.resources γ ys)

/-- The input heap is already inside. The outer frame governs lexical lookup.
    The observation may change the ledger and spend exactly cost slots. -/
def Inside (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (e : Expr)
    (v : Value) (ys : List α) (cost : Nat) :=
  ∀ {m rest} (γ : GName) (k : Code) (vs : Stack), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (.eval e :: k) vs m.enter) m.enter (L.resources γ xs) k vs
      (insideResult L ys rest (n+cost) γ v)

theorem Inside.deref (ptr : Inside L p xs n e (.ptr a) ys cost)
    (load : ∀ {out rest γ}, Frame L ys rest (n+cost) out →
      iprop(heap γ out ∗ L.resources γ ys ⊢
        ⌜out.designate (.ptr a) = .ok (.loc a) ∧ out.load (.loc a) = .ok v⌝)) :
    Inside L p xs n (.cast i "LValueToRValue" (.unary l "*" false e)) v ys cost := by
  intro m rest γ k vs h ordinary hist Q R next
  let K := Instr.unary l "*" false :: .cast i "LValueToRValue" :: k
  have start : To p
      (.live (.eval (.cast i "LValueToRValue" (.unary l "*" false e)) :: k) vs m.enter)
      (.live (.eval e :: K) vs m.enter) := To.step rfl rfl (Segment.one rfl rfl)
  apply start.wp
  apply ptr γ K vs h (fun _ _ => ordinary _ _) hist Q R
  intro exit actual ev
  unfold insideResult
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,out,rfl,after⟩ := facts
  have back : heap γ out.enter ⊢ heap γ out := heap.transport (fun _ _ h => h) after.runtime
  have access : heap γ out.enter ∗ L.resources γ ys ⊢
      ⌜out.enter.designate (.ptr a) = .ok (.loc a) ∧ out.enter.load (.loc a) = .ok v⌝ :=
    (sep_mono_left back).trans (load after)
  ihave %ok := access $$ [$W $A]
  have read : To p (.live K (.ptr a :: vs) out.enter) (.live k (v :: vs) out.enter) := by
    refine To.step (u := .live (.cast i "LValueToRValue" :: k) (.loc a :: vs) out.enter)
      ?_ rfl (Segment.one ?_ rfl)
    · change [applyUnary _ "*" false _ _ _] = _
      simp [applyUnary,pop,unaryOp,ok.1,Theseus.checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · change [applyCast _ "LValueToRValue" _ _ _] = _
      simp [applyCast,castValue,ok.2,pop,Theseus.checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have done := next (.value v) out.enter []
  simp only [resume,List.append_nil] at done ⊢
  iapply read.wp done
  unfold insideResult
  iframe W A F
  ipureintro
  exact ⟨rfl,rfl,out,rfl,after⟩

/-- Pop only the empty scope and return the post-observation store. -/
theorem Inside.returning (read : Inside L p xs n e v ys cost) :
    Returning L p xs n e v ys cost := by
  intro m rest γ k vs ok ordinary hist Q R next
  have enter : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) ok.runtime
  iintro ⟨W,A,F⟩
  ihave H := enter $$ W
  iapply (read γ (.jump .ret :: .leave :: k) vs ok ordinary hist Q R ?_) $$ [$H $A $F]
  intro exit actual word
  unfold insideResult
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,out,rfl,after⟩ := facts
  have back : heap γ out.enter ⊢ heap γ out := heap.transport (fun _ _ h => h) after.runtime
  have jump : To p (resume (.jump .ret :: .leave :: k) vs (.value v) out.enter)
      (resume k vs (.ret v) out) := Arguments.jumpScope rfl
  ihave B := back $$ W
  iapply jump.wp (next (.ret v) out []) $$ [$B $F A]
  unfold result
  iframe A
  ipureintro
  exact ⟨rfl,rfl,after⟩

/-- The same early exit as Run.innerCall, without a .call shape premise.
    Cleanup receives the actual post-frame and its updated size. -/
theorem Run.innerExpression (read : Returning L p xs n e (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some e)] :: ss) x := by
  subst z
  intro γ Q m finish before
  let k := ss.map Instr.exec ++ End.normal.suffix
  have go : To p (.live (.exec (.block [.ret (some e)]) :: k) [] m)
      (.live (.eval e :: .jump .ret :: .leave :: k) [] m.enter) :=
    Arguments.block.trans (Segment.one rfl rfl)
  apply go.wp
  refine (read γ k [] before (End.normal.ordinary ss)).use ?_
  intro exit mid w
  unfold result
  iintro ⟨W,%facts,A⟩
  obtain ⟨rfl,rfl,current⟩ := facts
  have leave := cleanup (γ := γ) (k := .jump .ret :: endCall) (vs := [.num x])
    current.live current.scopes rfl (by rwa [current.size])
  simp only [resume,List.append_nil]
  iapply (earlyJump ss).wp (leave.use (fun exit out w => by
    iintro ⟨W,%done⟩
    obtain ⟨rfl,after⟩ := done
    simp only [resume,List.nil_append]
    iapply finish _ _ after.scopes (after.empty current) $$ W)) $$ [$W $A]

end Theseus.Framework.Automatic
