import Theseus.Library.Queue.ClientSites

/-! Start a caller by allocating the backing array and constructing an
empty FIFO from its public rule. The scalar-declaration rule frames both
a raw slice and an already constructed FIFO. -/
noncomputable section
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {d : Layout} {n row : Nat} {m : Memory} {γ : GName}
  {old answer : Int} {k : Code} {V : View} {f : Fresh} {Φ : Post} {P F : Assertion}

theorem start {ss : List Stmt}
    (entry : initial p = .live [.exec (.block (d.array n :: ss)), .endCall "main" .int] [] {})
    (pos : 0 < n) (size : n ≤ 2^30)
    (next : ∀ γ, iprop(heap γ (d.values n) ∗ slice γ d.dataSite.addr 0 (List.replicate n 0) ∗
      owner γ d.dataSite.blocks.size .auto .int n ⊢
      wp p (.live (rest ss) [] (d.values n)) [] (post answer))) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have nz : d.dataSite.blocks.size ≠ 0 := Nat.one_ne_zero
  have init := Automatic.Site.declareZeros (p := p) (loc := d.loc 4 17)
    nz (by change 1 < 2^31; decide) (by omega) pos (rest ss) []
  apply init.wp
  have enter : heap γ {} ⊢ heap γ d.dataSite.before :=
    heap.transport (fun _ _ h => h) rfl
  refine BIBase.Entails.trans (BIBase.Entails.trans of_scalar enter) ?_
  refine BIBase.Entails.trans ?_ wp_update
  have issue := Automatic.Site.zeroIssue (γ := γ) (n := n) nz rfl
  have run := next γ
  unfold Layout.values post at run
  iintro W
  imod issue $$ W with ⟨W,A,X⟩
  imodintro
  iapply run $$ [$W $X $A]

theorem declare {s : Local} (id : s.id = d.out) (before : s.before = m)
    (runtime : m.constantFloor = none) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (fits : Fits old)
    (next : heap γ (s.install (s.liveInt old)) ∗ P ∗
      output ⟨m.blocks.size,0⟩ 0 old γ ∗ owner γ m.blocks.size .auto .int 1 ∗ F ⊢
      wp p (.live k [] (s.install (s.liveInt old))) [] Φ) :
    heap γ m ∗ P ∗ F ⊢ wp p (.live (.exec (d.scalar row old) :: k) [] m) [] Φ := by
  subst m
  have run := Automatic.Site.declareInt (s := s) (p := p) (loc := d.loc row 13)
    nz room fits k []
  rw [id] at run
  apply run.wp
  refine BIBase.Entails.trans ?_ wp_update
  have issue := Automatic.Site.intIssue (s := s) (γ := γ) (z := old) nz runtime
  simp only [Automatic.Site.addr,slice] at issue
  simp only [output,Automatic.Site.before] at next
  iintro ⟨W,H,F⟩
  imod issue $$ W with ⟨W,O,X,-⟩
  imodintro
  iapply next $$ [$W $H $X $O $F]

theorem construct (spec : Spec p V) (prior : d.prior f n) (pos : 0 < n) (size : n ≤ 2^30)
    (next : ∀ out, Constructed f out → V.live f.site n out →
      iprop(heap γ out ∗ V.own f.site 0 n γ [] ∗ F ⊢ wp p (.live k [] out) [] Φ)) :
    heap γ f.before ∗ slice γ d.dataSite.addr 0 (List.replicate n 0) ∗ F ⊢
      wp p (.live (.exec (d.construct n row) :: k) [] f.before) [] Φ := by
  have run := spec.construct f γ 0 (List.replicate n 0)
    ⟨ty,.prvalue,d.loc row 12⟩ (d.dataArg n row) (lit (d.loc row 20) n) k [] rfl
  rw [List.length_replicate] at run
  have small := prior.2.2.1
  have rule := run (prior.argument pos) (evalLiteral (by unfold Fits; omega))
    prior.range pos size (by omega)
  unfold Fresh.stmt Fresh.binding at rule
  rw [prior.1,prior.2.1] at rule
  refine rule [] Φ F ?_
  intro e out ev
  iintro ⟨W,⟨%facts,Q⟩,F⟩
  obtain ⟨rfl,rfl,built,live⟩ := facts
  simp only [resume,List.append_nil]
  iapply next out built live $$ [$W $Q $F]

/-- Eleven block indices have been reserved by the first test in either
order, including the null slot and the constructor's retired temporaries. -/
theorem verify {tests : List Test} {ret : Return} (spec : Spec p V)
    (entry : Entry p d n old tests ret) (distinct : Distinct d)
    (positive : 0 < n) (size : n ≤ 2^30) (fits : Fits old)
    (room : 11 + expense ret tests ≤ 2^31)
    (ok : valid n ret answer tests [] old = true) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  unfold Entry Layout.declarations at entry
  cases first : d.outFirst with
  | true =>
    rw [first,ite_eq_left rfl] at entry
    refine start (d := d) (n := n) (ss := [d.scalar 5 old,d.construct n 6] ++ body d tests ret)
      entry positive size ?_
    intro γ
    refine declare (s := d.early n) (d := d) (row := 5) (old := old)
      rfl rfl rfl (by change 2 ≠ 0; decide) (by change 2 < 2^31; decide) fits ?_
    refine construct (f := d.createLast n old) spec (Layout.priorLast distinct) positive size ?_
    intro out built live
    exact script spec live (Layout.lastContext built distinct first)
      (by rw [built.size]; exact room) ok
  | false =>
    rw [first,ite_eq_right Bool.false_ne_true] at entry
    refine start (d := d) (n := n) (ss := [d.construct n 5,d.scalar 6 old] ++ body d tests ret)
      entry positive size ?_
    intro γ
    refine construct (f := d.createFirst n) spec (Layout.priorFirst distinct) positive size ?_
    intro out built live
    have slots : out.blocks.size = 10 := built.size
    have rt := (V.range live).runtime
    refine declare (s := d.late n out) (d := d) (row := 6) (old := old)
      rfl (Layout.late_before built) rt (by omega) (by omega) fits ?_
    let y := d.late n out
    have keep : ∀ (j : Nat), j < out.blocks.size →
        (y.install (y.liveInt old)).blocks[j]? = out.blocks[j]? := by
      intro j lt
      simp [y,Layout.late,Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt]
    have still := V.extend live keep (by rfl)
    have count : (y.install (y.liveInt old)).blocks.size = 11 := by
      simp [y,Layout.late,Automatic.Site.install,slots]
    exact script spec still (Layout.firstContext built distinct first)
      (by rw [count]; exact room) ok

end Theseus.Library.Queue.Client
