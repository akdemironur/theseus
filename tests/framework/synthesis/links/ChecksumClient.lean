import ChecksumPublic

noncomputable section
namespace Theseus.Tests.SumClient
open Library Library.IntList Library.IntList.Caller Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {ys : List Node} {m : Memory}
  {x y : Node} {split : Split} {f : File} {r : Places} {old : Int}
  {post : Logic.Post} {k : Code} {vs : Stack}

def field (f : File) : Expr :=
  .member (info ptrTy (f.pos 11 24) .lvalue) (.var (info ty (f.pos 11 24) .lvalue) f.a) "d4"
def call (f : File) : Expr := .call (info .int (f.pos 11 7)) key [field f]
def test (f : File) : Expr := .binary (info .bool (f.pos 11 7)) "!=" (call f) (lit (f.pos 11 35) 3)
def fail (f : File) := Stmt.block [.ret (some (lit (f.pos 11 45) 3))]
def check (f : File) := Stmt.branch (test f) (fail f) .skip

theorem handoff (release : Open split) (op : Loan p split)
    (c : Context concrete m f r [x,y] ys) (phase : Object.Ordinary k)
    (room : m.blocks.size + 5 ≤ 2^31)
    (next : ∀ out, Context concrete out f r [y,x] ys → out.blocks.size = m.blocks.size + 5 →
      iprop(heap γ out ∗ concrete.own γ (r.a f) [y,x] ∗ concrete.own γ (r.b f) ys ∗
        owner γ r.result .auto .int 1 ∗ integer γ r.out 0 old ⊢
        wp p (.live k (.num 3 :: vs) out) [] post)) :
    heap γ m ∗ concrete.own γ (r.a f) [x,y] ∗ concrete.own γ (r.b f) ys ∗
      owner γ r.result .auto .int 1 ∗ integer γ r.out 0 old ⊢
      wp p (.live (.eval (call f) :: k) vs m) [] post := by
  have member : Eval p (field f) m (.loc (r.a f).field) m :=
    Eval.member (Eval.var c.first) (c.pair.left.1.active (.inl rfl)).member
  have step := op (γ:=γ) (k:=k) (vs:=vs) (xs:=[x]) (ys:=[y])
    (s:=r.a f) c.pair.left (by change 2 ≤ 65535; decide) room phase
    (info .int (f.pos 11 7)) [0] (.loc (r.a f).field :: vs) rfl
  let F := iprop(concrete.own γ (r.b f) ys ∗ owner γ r.result .auto .int 1 ∗ integer γ r.out 0 old)
  apply To.wp Arguments.call1
  apply To.wp (member _ _)
  refine (step.frame F).use ?_
  intro ex out ev
  dsimp only [F]
  iintro ⟨W,⟨%facts,H⟩,B,O,X⟩
  obtain ⟨rfl,rfl,e,live⟩ := facts
  have ctx : Context concrete out f r [y,x] ys :=
    ⟨restore c.pair live e,c.distinct,e.scopes.trans c.scopes⟩
  have own : split γ (r.a f) [x] [y] ⊢ concrete.own γ (r.a f) [y,x] := join release
  ihave A := own $$ H
  simp only [resume,List.append_nil]
  rw [show sum ([x] ++ [y]) = 3 by change (2 : Int) * (2+1) / 2 = 3; decide]
  iapply next out ctx e.size $$ [$W $A $B $O $X]

theorem compareResult (release : Open split) (op : Loan p split)
    (c : Context concrete m f r [x,y] ys) (phase : Object.Ordinary k)
    (room : m.blocks.size + 5 ≤ 2^31)
    (next : ∀ out, Context concrete out f r [y,x] ys → out.blocks.size = m.blocks.size + 5 →
      Goal p concrete γ out f r [y,x] ys old k post) :
    Goal p concrete γ m f r [x,y] ys old (.exec (check f) :: k) post := by
  let i := info .bool (f.pos 11 7)
  let cont := Instr.choose i [.exec (fail f)] [.exec .skip] :: k
  have start : To p (.live (.exec (check f) :: k) [] m)
      (.live (.eval (test f) :: cont) [] m) := Segment.one rfl rfl
  have finish : ∀ out rev, To p (.live (.binary i "!=" rev :: cont) [.num 3,.num 3] out)
      (.live k [] out) := by
    intro out rev
    cases rev <;> exact To.step (u := .live cont [.num 0] out) rfl rfl (To.step rfl rfl (Exec.skip k []))
  unfold Goal at *
  apply start.wp
  apply wp_next
  intro u h
  have silent : ∀ u, RollbackTrace.observe
      (.live (.eval (test f) :: cont) [] m) u = [] := fun _ => rfl
  rw [silent,List.append_nil]
  cases h with
  | binary plan =>
    rw [← plan_iff.mp plan]
    change _ ⊢ wp p (.live (.eval (call f) :: .eval (lit (f.pos 11 35) 3) ::
      .binary i "!=" false :: cont) [] m) [] post
    refine handoff release op c (fun _ _ => phase _ _) room ?_
    intro out ctx size
    apply To.wp ((Caller.literal (p:=p) (m:=out) (x:=3) (f.pos 11 35) (by unfold Fits; decide)) _ _)
    exact (finish out false).wp (next out ctx size)
  | rightFirst =>
    apply To.wp ((Caller.literal (p:=p) (m:=m) (x:=3) (f.pos 11 35) (by unfold Fits; decide)) _ _)
    refine handoff release op c (fun _ _ => phase _ _) room ?_
    intro out ctx size
    exact (finish out true).wp (next out ctx size)
  | interleave _ ht _ | nestedOrder _ ht _ _ _ =>
    have flat : callTree? (test f) = none := rfl
    unfold test at flat
    rw [flat] at ht
    contradiction
  | scalarOrder _ reg _ =>
    cases reg.2.1 with
    | binary _ _ left _ =>
      cases left with
      | invoke _ _ member => cases member

end Theseus.Tests.SumClient
