import SeriesPublic
import SeriesProgram
import Theseus.Logic.CheckedBatch
import Theseus.Logic.ReturnRules

/-! The argument expression reads the caller's local. Keep its ticket
    across the call and read the same integer again when returning. -/
noncomputable section
namespace Theseus.Tests.SeriesClient
open SeriesInput Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def id := "_Z6seriesi"
def i (loc : String) (cat : Cat := .prvalue) : Info :=
  ⟨.int,cat,"tests/framework/synthesis/links/series.cpp:" ++ loc⟩

def arg : Addr := ⟨1,0⟩
def dest : Addr := ⟨2,0⟩
def reserved (name : String) : Block :=
  { storage := .auto, phase := .reserved, localDecl := some name, ty := some .int,
    size := 1, fill := .uninit, cells := ∅ }
def box (name : String) (n : Int) : Block :=
  { reserved name with phase := .live, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num n) }
def ready : Memory :=
  ⟨#[none,some (box "d19" 9),some (reserved "d20")],
    [{names := [("d20",dest),("d19",arg)], owned := [2,1]},{}]⟩
def released : Memory :=
  {ready with blocks := #[none,some (box "d19" 9),some (reserved "d20"),none,none,none]}
def after : Memory :=
  {ready with blocks := #[none,some (box "d19" 9),some (box "d20" 65),none,none,none]}
def read (name loc : String) : Expr :=
  .cast (i loc) "LValueToRValue" (.var (i loc .lvalue) name)
def tail : Code :=
  [.initLocal (i "5:17") ⟨"d20",.int,false⟩ dest,
   .exec (.ret (some (.binary (i "6:12") "+" (read "d20" "6:12") (read "d19" "6:20")))),
   .leave,.endCall "main" .int]

theorem prepare : To program (initial program)
    (.live (.invoke (i "5:17") id [0] :: tail) [.num 9] ready) := by
  let first : Memory := ⟨#[none,some (box "d19" 9)],
    [{names := [("d19",arg)], owned := [1]},{}]⟩
  have start : initial program =
      .live [.exec (program.funcs[10].body),.endCall "main" .int] [] {} := rfl
  have value : Slot ready arg (box "d19" 9) 0 .int .live (.num 9) :=
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  rw [start]
  refine Arguments.block.trans (Arguments.seq.trans ?_)
  refine (Arguments.declLit (out := first) rfl rfl).trans (Arguments.seq.trans ?_)
  exact (Arguments.declCall (out := ready) rfl).trans (Arguments.call1.trans
    (eval_read (Eval.var rfl) value (by simp) _ _))

theorem restore {out : Memory} (h : Changes ready out 3 (fun _ => False)) : out = released := by
  have eq : out.blocks = released.blocks := by
    apply Array.ext_getElem?
    intro j
    have size : out.blocks.size = 6 := h.size
    by_cases small : j < 3
    · have prev := h.same j small (fun h => h)
      rcases j with _|_|_|j <;> first | exact prev | omega
    by_cases endAt : j < 6
    · have retired := h.retired j (Nat.le_of_not_gt small) (by omega)
      rcases j with _|_|_|_|_|_|j <;> first | omega | exact retired
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by change 6 ≤ _; omega)]
  change Memory.mk out.blocks out.scopes = _
  rw [eq,h.scopes]; rfl

theorem finish {out : Memory} (h : Changes ready out 3 (fun _ => False))
    (got : ∃ b, Slot out arg b 0 .int .live (.num 9)) :
    To program (.live tail [.num 65] out) (.final (.normal 74)) := by
  obtain rfl := restore h
  obtain ⟨b,stored⟩ := got
  have keep : Slot after arg b 0 .int .live (.num 9) :=
    stored.transport rfl rfl
  have fresh : Slot after dest (box "d20" 65) 0 .int .live (.num 65) :=
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  have sum : Eval program (.binary (i "6:12") "+" (read "d20" "6:12") (read "d19" "6:20"))
      after (.num 74) after :=
    Eval.add rfl (fun _ _ => rfl) (eval_read (Eval.var rfl) fresh (by simp))
      (eval_read (Eval.var rfl) keep (by simp)) (by unfold Fits; decide)
  exact (Arguments.initInt (out := after) rfl).trans ((Arguments.ret sum).trans
    ((Arguments.jumpScope rfl).trans (Arguments.mainReturn rfl)))

theorem issued (γ : GName) : world γ {} ⊢ |==> (heap γ ready ∗ integer γ arg 0 9) := by
  refine of_scalar.trans ?_
  have issue : heap γ {} ⊢ |==> (heap γ ready ∗ tickets γ [(cellKey arg,.cell 0 .int .live (.num 9))]) :=
    issue_checked (by decide) rfl
  refine issue.trans (bupd_mono ?_)
  simp only [tickets,integer,cell]
  iintro ⟨W,X,-⟩
  iframe

theorem caller (op : Spec program id) : VerifiedMain program (· = 74) (fun _ => False) := by
  intro γ
  apply prepare.wp
  have run := op (n := 9) (m := ready) (k := tail) (vs := []) γ rfl (by decide)
    (by decide) (by decide) (fun _ _ => rfl) (integer γ arg 0 9)
    (i "5:17") [0] [.num 9] rfl
  refine (issued γ).trans (bupd_mono ?_ |>.trans wp_update)
  apply run.use
  intro e out ev
  rw [show answer 9 = 65 by decide]
  iintro ⟨W,⟨%post,X⟩⟩
  rcases post with ⟨rfl,rfl,shape⟩
  ihave %cell := Indexed.agreement $$ [$W $X]
  have done : heap γ out ⊢ wp program (.live tail [.num 65] out) [] (results (· = 74) (fun _ => False)) := by
    apply (finish shape cell).wp
    apply wp_end
    unfold results
    iintro -
    ipureintro
    rfl
  simp only [resume,List.nil_append]
  iapply done $$ W

#print axioms caller
end Theseus.Tests.SeriesClient
