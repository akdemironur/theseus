import Theseus.Framework.ResidualLink
import ResidualPrograms
import Theseus.Library.Queue.Calls
import Theseus.Framework.Normalize

/-! Finish the empty operation from invocation through the caller's next
    instruction. The branch and refusal block are entries 4 and 5 of the
    existing eight-row header table. Neither assumes an empty caller. -/
noncomputable section
namespace ResidualCases.QueueRefusal
open Theseus Library Library.Queue Library.Circular Logic Logic.Indexed
open Framework Framework.Residual Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The reference consumes no slot. The receiver consumes exactly one.
    Every prior block, the empty queue and the output cell survive. -/
structure Keeps (m out : Memory) (s : Queue.Site) (q : Buffer Int)
    (a : Addr) (c : Block) (j : Nat) (y : Int) : Prop where
  exactStore : out = retired m 1
  size : out.blocks.size = m.blocks.size + 1
  hole : out.blocks[m.blocks.size]? = some none
  prior : ∀ t, t < m.blocks.size → out.blocks[t]? = m.blocks[t]?
  ready : Ready out s q
  output : Slot out a c j .int .live (.num y)

def RefusalAt (p : Program) : Prop :=
  ∀ {m : Memory} {s : Queue.Site} {q : Buffer Int} {n : Nat}
    {a : Addr} {c : Block} {j : Nat} {y : Int} {i : Info} {order : List Nat}
    {stack vs : Stack} {k : Code},
    Ready m s q → Represents q n [] →
    Slot m a c j .int .live (.num y) → gather order stack = ([.ptr s.loc,.loc a],vs) →
    Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    ∀ (P : Logic.Assertion) (hist : Word) (post : Post),
      (∀ out, Keeps m out s q a c j y →
        P ⊢ wp p (.live k (.num 0 :: vs) out) hist post) →
      P ⊢ wp p (.live (.invoke i popName order :: k) stack m) hist post

def Refusal : Prop := ∀ {p : Program}, Header.Linked library p → RefusalAt p

variable {p : Program} {m : Memory} {s : Queue.Site} {q : Buffer Int} {n : Nat}
  {a : Addr} {c : Block} {j : Nat} {y : Int} {i : Info} {order : List Nat}
  {stack vs : Stack} {k : Code}

theorem kept (ready : Ready m s q) (target : Slot m a c j .int .live (.num y)) :
    Keeps m (retired m 1) s q a c j y := by
  have lt := (Array.getElem?_eq_some_iff.mp target.present).choose
  refine ⟨rfl, retired_size m 1, ?_, fun _ h => retired_at 1 h, ready.retire 1,
    target.transport (retired_at 1 lt) target.runtime⟩
  simp [retired, Object.holes]

abbrev mid (m : Memory) (s : Queue.Site) (a : Addr) := localMem s (.ref "d7" a) m
def suffix (k : Code) := Source.popBody.tail.map Instr.exec ++ exitCode popName .bool k
def reject := Source.reject Source.empty "21:28"
def refusalBlock := Stmt.block [Source.retBool "21:28" 0]

theorem beginPop (link : Header.Linked library p) (ready : Ready m s q)
    (target : Slot m a c j .int .live (.num y))
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live (.exec reject :: suffix k) vs (mid m s a)) := by
  have l := ready.layout
  refine (Method.enter (arg := .ref "d7" a) (cls := cls) (code := .seq [.block Source.popBody])
    (result := .bool) rfl (Source.pop_def link) phase ready.runtime space ⟨c,target.element⟩
    l.mostDerived l.checkCall l.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem evaluates (ready : Ready m s q) (empty : Represents q n []) :
    Eval p Source.empty (mid m s a) (.num 1) (mid m s a) := by
  have test := (ready.inside (arg := .ref "d7" a)
    (by simp only [Method.Arg.distinct]; decide)).empty (p := p)
  rw [empty.count] at test
  exact test

/-- Unwind both nested scopes, skip the success path and retire the receiver. -/
theorem finishPop :
    To p (.live (.exec (Source.retBool "21:28" 0) :: .leave :: suffix k) vs (mid m s a).enter)
      (.live k (.num 0 :: vs) (retired m 1)) := by
  refine (Arguments.ret Eval.lit).trans ((Arguments.jumpScope rfl).trans ?_)
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall popName .bool :: k)
    (.num 0 :: vs) (mid m s a)) rfl rfl ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num 0 :: vs)
    (Method.frame cls s.loc (.ref "d7" a) m)) rfl rfl ?_
  exact Method.leave

/-- One common source script for the counting and sharing modes. -/
local macro "run_pop" : tactic =>
  `(tactic| (
    intro p link m s q n a c j y i order stack vs k ready empty target hd phase room P hist post caller
    apply (beginPop (i := i) link ready target hd phase room).wp
    apply To.wp (Segment.one (t := .live (.eval Source.empty ::
      .choose Source.empty.info [.exec refusalBlock] [.exec .skip] :: suffix k) vs (mid m s a)) rfl rfl)
    apply (evaluates (a := a) (p := p) ready empty _ _).wp
    apply (To.choose (b := true) rfl).wp
    apply Arguments.block.wp
    exact finishPop.wp (caller _ (kept ready target))))

theorem direct : Refusal := by
  cpp_count_terms => run_pop

theorem normalized : Refusal := by
  cpp_share_terms => run_pop

def branch : Residual.Site := ⟨popName,2,[0,0],.branch⟩
def yes : Residual.Site := ⟨popName,2,[0,0,1],.block⟩

def compactSites : List Residual.Site := [branch, yes]
def compactRows : List Row := cpp_residual% library compactSites
theorem compactBuilt : specialize library compactSites = some compactRows := rfl

/-- Both table sizes must discharge the same call. Only the evidence
    for the table and the two row positions vary. -/
local macro "run_rows" cert:ident first:num second:num : tactic =>
  `(tactic| (
    intro p link m s q n a c j y i order stack vs k ready empty target hd phase room P hist post caller
    apply (beginPop (i := i) link ready target hd phase room).wp
    have built := linkedRows link $cert
    refine applyGuard (i := $first) (q := branch) (t := Source.empty)
      (yes := [.exec refusalBlock]) (no := [.exec .skip]) (b := true)
      built rfl (linkedStatement link rfl) rfl (evaluates ready empty) rfl ?_
    refine applyRow (i := $second) (q := yes) (s := refusalBlock)
      (r := .enter [.exec (Source.retBool "21:28" 0)]) (k := suffix k)
      built rfl (linkedStatement link rfl) rfl ?_
    exact finishPop.wp (caller _ (kept ready target))))

theorem specialized : Refusal := by
  cpp_count_terms => run_rows queueBuilt 4 5

theorem compact : Refusal := by
  cpp_count_terms => run_rows compactBuilt 0 1

/-- The previously published operation supplies the same caller judgment. -/
theorem reference : Refusal := by
  intro p link m s q n a c j y i order stack vs k ready empty target hd phase room P hist post caller
  exact (pop_empty (i := i) link ready empty target hd phase room).wp (caller _ (kept ready target))

end ResidualCases.QueueRefusal
end
