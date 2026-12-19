import Theseus.Logic.IntClients
import Theseus.Logic.Programs

/-! Legacy step lemmas for the reference translation. These are independent
of the source proof of reference_client. -/
namespace Theseus.Logic.IntClients
open Arguments

private theorem chain {p : Program} {s t u : State} (h : To p s t) (g : To p t u) :
    To p s u := h.trans g

def pos (file line : String) (cat : Cat := .prvalue) : Info := ⟨.int,cat,file ++ ":" ++ line⟩

def get (file line id : String) : Expr :=
  .cast (pos file line) "LValueToRValue" (.var (pos file line .lvalue) id)

def sum (file l r a b : String) : Expr :=
  .binary (pos file l) "+" (get file l a) (get file r b)

def refFile := "examples/reference.cpp"
def refInfo := pos refFile "4:13"
def refBlock := integer "d1" 40
def refMem : Memory :=
  ⟨#[none,some refBlock,some (reserved "d2")],
    [{ names := [("d2",⟨2,0⟩), ("d1",x)], owned := [2,1] },{}]⟩
def refAnswer := sum refFile "5:12" "5:16" "d1" "d2"
def refK : Code := [.initLocal refInfo ⟨"d2",.int,false⟩ ⟨2,0⟩,
  .exec (.ret (some refAnswer)), .leave, .endCall "main" .int]

theorem ref_x : HasInt refMem x refBlock 40 :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ref_start : To reference (initial reference)
    (.live (.invoke refInfo "_Z4bumpRi" [0] :: refK) [.loc x] refMem) := by
  refine chain Arguments.block (chain Arguments.seq ?_)
  refine chain (declLit (out := first "d1" 40) rfl rfl) (chain Arguments.seq ?_)
  refine chain (declCall (out := refMem) rfl) ?_
  exact To.step rfl rfl (Segment.one rfl rfl)

def refFinal : Memory :=
  { refMem with blocks := #[none,some (integer "d1" 41),some (integer "d2" 41)] }

theorem ref_end : To reference (.live refK [.num 41] (putInt refMem x refBlock 41))
    (.final (.normal 82)) := by
  have result : Eval reference refAnswer refFinal (.num 82) refFinal :=
    Eval.binary
      (Eval.cast (Eval.var (v := .loc x) rfl) (by decide) (w := .num 41) rfl)
      (Eval.cast (Eval.var (v := .loc ⟨2,0⟩) rfl) (by decide) (w := .num 41) rfl)
      rfl rfl rfl rfl
  exact chain (initInt (out := refFinal) rfl) (chain (Arguments.ret result)
    (chain (jumpScope rfl) (mainReturn rfl)))

end Theseus.Logic.IntClients
