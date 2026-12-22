import StridePublic
import StrideProgram
import Theseus.Logic.CheckedBatch
import Theseus.Logic.ReturnRules

/-! Both references are borrowed at the actual invocation. The result is
    initialized after the call and added to the returned cursor. -/
noncomputable section
namespace Theseus.Tests.StrideClient
open StrideInput Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def id := "_Z12stride_untilRiRKi"
def i (loc : String) (cat : Cat := .prvalue) : Info :=
  ⟨.int,cat,"tests/framework/synthesis/links/progress.cpp:" ++ loc⟩

def cursor : Addr := ⟨1,0⟩
def target : Addr := ⟨2,0⟩
def dest : Addr := ⟨3,0⟩
def reserved (name : String) : Block :=
  { storage := .auto, phase := .reserved, localDecl := some name, ty := some .int,
    size := 1, fill := .uninit, cells := ∅ }
def data (n : Int) := (∅ : Std.TreeMap Nat Value).insert 0 (.num n)
def box (name : String) (xs : Std.TreeMap Nat Value) : Block :=
  { reserved name with phase := .live, cells := xs }
def before (xs : Std.TreeMap Nat Value) : Memory :=
  ⟨#[none,some (box "d2" xs),some (box "d3" (data 9)),some (reserved "d4")],
    [{names := [("d4",dest),("d3",target),("d2",cursor)], owned := [3,2,1]},{}]⟩
def ready := before (data 2)
def after (xs : Std.TreeMap Nat Value) : Memory :=
  {before xs with blocks := #[none,some (box "d2" xs),some (box "d3" (data 9)),some (box "d4" (data 11))]}
def read (name loc : String) : Expr :=
  .cast (i loc) "LValueToRValue" (.var (i loc .lvalue) name)
def left := Expr.var (i "6:29" .lvalue) "d2"
def right := Expr.cast (i "6:38" .lvalue) "NoOp" (.var (i "6:38" .lvalue) "d3")
def atCall := .eval (.call (i "6:16") id [left,right]) :: ([] : Code)
def tail : Code :=
  [.initLocal (i "6:16") ⟨"d4",.int,false⟩ dest,
   .exec (.ret (some (.binary (i "7:12") "+" (read "d4" "7:12") (read "d2" "7:19")))),
   .leave,.endCall "main" .int]

theorem prepare : To program (initial program) (.live (atCall ++ tail) [] ready) := by
  let first : Memory := ⟨#[none,some (box "d2" (data 2))],
    [{names := [("d2",cursor)], owned := [1]},{}]⟩
  let second : Memory := ⟨#[none,some (box "d2" (data 2)),some (box "d3" (data 9))],
    [{names := [("d3",target),("d2",cursor)], owned := [2,1]},{}]⟩
  have start : initial program =
      .live [.exec (program.funcs[1].body),.endCall "main" .int] [] {} := rfl
  rw [start]
  refine Arguments.block.trans (Arguments.seq.trans ?_)
  refine (Arguments.declLit (out := first) rfl rfl).trans (Arguments.seq.trans ?_)
  refine (Arguments.declLit (out := second) rfl rfl).trans (Arguments.seq.trans ?_)
  exact Arguments.declCall rfl

theorem rebuild {out : Memory} (h : Changes ready out 0 (· = cursor.block)) :
    ∃ xs, out = before xs := by
  obtain ⟨xs,slot⟩ := h.shape 1 (box "d2" (data 2)) rfl
  refine ⟨xs,?_⟩
  have eq : out.blocks = (before xs).blocks := by
    apply Array.ext_getElem?
    intro j
    have size : out.blocks.size = 4 := h.size
    rcases j with _|_|_|_|j
    · exact h.dead _ rfl
    · exact slot
    · exact h.same 2 (by decide) (by decide)
    · exact h.same 3 (by decide) (by decide)
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by change 4 ≤ _; omega)]
  change Memory.mk out.blocks out.scopes = _
  rw [eq,h.scopes]; rfl

theorem finish {out : Memory} (h : Changes ready out 0 (· = cursor.block))
    (got : ∃ b, Slot out cursor b 0 .int .live (.num 11)) :
    To program (.live tail [.num 11] out) (.final (.normal 22)) := by
  obtain ⟨xs,rfl⟩ := rebuild h
  obtain ⟨b,stored⟩ := got
  have keep : Slot (after xs) cursor b 0 .int .live (.num 11) :=
    stored.transport rfl rfl
  have fresh : Slot (after xs) dest (box "d4" (data 11)) 0 .int .live (.num 11) :=
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  have sum : Eval program (.binary (i "7:12") "+" (read "d4" "7:12") (read "d2" "7:19"))
      (after xs) (.num 22) (after xs) :=
    Eval.add rfl (fun _ _ => rfl) (eval_read (Eval.var rfl) fresh (by simp))
      (eval_read (Eval.var rfl) keep (by simp)) (by unfold Fits; decide)
  exact (Arguments.initInt (out := after xs) rfl).trans ((Arguments.ret sum).trans
    ((Arguments.jumpScope rfl).trans (Arguments.mainReturn rfl)))

def pack : Batch :=
  [(cellKey cursor,.cell 0 .int .live (.num 2)),(cellKey target,.cell 0 .int .live (.num 9))]

theorem issued (γ : GName) : world γ {} ⊢ |==> (heap γ ready ∗ holdings γ cursor target 0 0 2 9) := by
  refine of_scalar.trans ?_
  have issue : heap γ {} ⊢ |==> (heap γ ready ∗ tickets γ pack) :=
    issue_checked (by decide) (by rfl)
  unfold pack at issue
  refine issue.trans (bupd_mono ?_)
  simp only [tickets,holdings,integer,cell]
  iintro ⟨W,X,Y,-⟩
  iframe

theorem caller (op : Spec program id) : VerifiedMain program (· = 22) (fun _ => False) := by
  intro γ
  apply prepare.wp
  apply wp_call2 (x := .loc cursor) (y := .loc target)
    (Eval.var rfl) (Eval.cast (Eval.var (v := .loc target) rfl) (by decide) rfl)
  intro order args gather
  have run := op (γ := γ) (g := 0) (h := 0) (x := 2) (limit := 9) (a := cursor) (b := target)
    (m := ready) (k := tail) (vs := []) (by unfold Fits; decide) (by unfold Fits; decide)
    (by decide) (by decide) (by decide) (fun _ _ => rfl) (i "6:16") order args gather
  change world γ {} ⊢ _
  refine (issued γ).trans (bupd_mono ?_ |>.trans wp_update)
  apply run.use
  intro e out ev
  unfold holdings
  rw [show answer 2 9 = 11 by decide]
  iintro ⟨W,⟨%post,X,T⟩⟩
  rcases post with ⟨rfl,rfl,shape⟩
  ihave %cell := Indexed.agreement $$ [$W $X]
  have done : heap γ out ⊢ wp program (.live tail [.num 11] out) [] (results (· = 22) (fun _ => False)) := by
    apply (finish shape cell).wp
    apply wp_end
    unfold results
    iintro -
    ipureintro
    rfl
  simp only [resume,List.nil_append]
  iapply done $$ W

#print axioms caller
end Theseus.Tests.StrideClient
