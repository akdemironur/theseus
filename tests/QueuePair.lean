import Theseus.Library.Queue.Frame
import Theseus.Library.Queue.ClientArray
import Theseus.Library.Reverse.ClientAccess

/-! Split one automatic array between two queue constructors. The public
rules give a joint path and both permissions without exposing a layout. -/
noncomputable section
namespace Theseus.Library.Queue.PairTest
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

private def data : Automatic.Site := ⟨"data",({} : Memory).blocks,{},[{}]⟩
private def cells := Automatic.Site.active 2 ∅
private def left : Fresh :=
  ⟨(data.install cells).blocks,"left",
    {names := [(data.id,data.addr)], owned := [data.blocks.size]},data.rest,data.addr⟩
private def right (m : Memory) : Fresh :=
  ⟨m.blocks,"right",left.scheduled,data.rest,advance data.addr 1⟩
private def arg (n : Nat) := Reverse.Client.offset data.id "data" "index" 2 n
private def ctor : Info := ⟨ty,.prvalue,"queue"⟩
private def one := Reverse.Client.atom "capacity" 1
private def make (id : String) (n : Nat) :=
  Instr.exec (.seq [.decl ⟨id,ty,false⟩ (.construct ctor ctorName [arg n,one])])
private def setup : Code :=
  [.exec (Automatic.Site.zeros data.id "data" 2), make "left" 0, make "right" 1]

theorem adjacent {γ : GName} {V : Queue.View} {p : Program} (spec : CertifiedSpec p V) :
    heap γ data.before ⊢ |==> (∃ out t, ⌜To p (.live setup [] data.before) (.live [] [] out) ∧
      Apart left.site t ∧ t.base = advance left.base 1 ∧ left.site.base.block = t.base.block ∧
      V.live left.site 1 out ∧ V.live t 1 out⌝ ∗ heap γ out ∗
      V.own left.site 0 1 γ [] ∗ V.own t 0 1 γ [] ∗ owner γ data.blocks.size .auto .int 2) := by
  have first : Reverse.Client.Buffer left.destination data.id data.blocks.size 2 :=
    ⟨by decide,by decide,rfl,⟨cells,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  have l : Range left.before left.base 1 := ⟨by decide,⟨cells,rfl,rfl,rfl,by decide⟩,rfl⟩
  have step := spec.construct left γ 0 [0] ctor (arg 0) one [make "right" 1] [] rfl
    (first.eval_offset (by decide) (by decide)) Eval.lit l (by decide) (by decide) (by decide)
  have issue : heap γ data.before ⊢ |==> (heap γ left.before ∗
      owner γ data.blocks.size .auto .int 2 ∗ slice γ data.addr 0 (List.replicate 2 0)) :=
    Automatic.Site.zeroIssue (s := data) (n := 2) (by decide) rfl
  simp only [List.length_singleton] at step
  iintro W
  imod issue $$ W with ⟨W,O,A⟩
  have halve : slice γ data.addr 0 (List.replicate 2 0) ⊢
      slice γ left.base 0 [0] ∗ slice γ (advance data.addr 1) 0 [0] :=
    slice.split [0] [0]
  ihave ⟨X,Y⟩ := halve $$ A
  imod step.segment (F := slice γ (advance data.addr 1) 0 [0]) $$ [$W $X $Y] with
    ⟨%e,%m,%ev,%path,W,⟨%post,L⟩,Y⟩
  obtain ⟨rfl,rfl,built,live⟩ := post
  have eq : (right m).before = m := by
    cases m
    have h := built.scopes
    dsimp at h
    rw [h]
    rfl
  have present : m.blocks[data.blocks.size]? = some (some cells) :=
    built.prior _ (by decide)
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have second : Reverse.Client.Buffer (right m).destination data.id data.blocks.size 2 := by
    refine ⟨by decide,by decide,rfl,⟨cells,?_,rfl,rfl,rfl,rfl⟩,rfl⟩
    simp only [Fresh.destination,right,Array.getElem?_push,Nat.ne_of_lt lt,↓reduceIte,present]
  have r : Range (right m).before (right m).base 1 :=
    ⟨second.nz,⟨cells,present,rfl,rfl,by change 1 + 1 ≤ 2; decide⟩,rfl⟩
  have space : (right m).bs.size + 8 ≤ 2^31 := by
    change m.blocks.size + 8 ≤ 2^31
    rw [built.size]
    decide
  have step2 := spec.construct (right m) γ 0 [0] ctor (arg 1) one [] [] rfl
    (second.eval_offset (by decide) (by decide)) Eval.lit r (by decide) (by decide) space
  have run := step2.segment (F := V.own left.site 0 1 γ [])
  rw [eq,show (right m).base = advance data.addr 1 from rfl] at run
  imod run $$ [$W $Y $L] with ⟨%e,%out,%ev,%path2,W,⟨%post,R⟩,L⟩
  obtain ⟨rfl,rfl,built2,live2⟩ := post
  imodintro
  iexists out
  iexists (right m).site
  iframe
  ipureintro
  refine ⟨?_,?_,rfl,rfl,V.extend live built2.prior (V.range live2).runtime,live2⟩
  · have init := Automatic.Site.declareZeros (s := data) (n := 2) (p := p) (loc := "data")
      (by decide) (by decide) (by decide) (by decide) [make "left" 0,make "right" 1] []
    exact init.trans (path.trans path2)
  · intro j hl hr
    have lo : m.blocks.size ≤ j := hr.1
    have hi : j ≤ left.bs.size + 4 := hl.2
    rw [built.size] at lo
    omega

-- If both constructors start at index zero the second borrow is impossible.
example {γ : GName} :
    slice γ data.addr 0 [0] ∗ slice γ data.addr 0 [0] ⊢ False := by
  iintro H
  ihave %bad := slice.disjoint (i := 0) (j := 0) (by decide) (by decide) $$ H
  exact (bad rfl).elim

#print axioms adjacent

end Theseus.Library.Queue.PairTest
