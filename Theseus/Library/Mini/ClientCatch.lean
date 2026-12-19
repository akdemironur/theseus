import Theseus.Library.Mini.ClientTests
import Theseus.Library.Mini.ClientSave
import Theseus.Library.CatchBlock

/-! A failed reserve keeps the original vector, reference and plan
live. Both parameter and exception are disposed after the four units
of observer work in the handler. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Free (k : Code) := ∀ j, held (Catch.object j) k = false
def checks (test err : Expr) : List Stmt := [.branch test (.block [.ret (some err)]) .skip]
def waiting (id : String) (test ok err : Expr) (k : Code) : Code :=
  .drop :: .exec (.ret (some ok)) :: .leave :: .handler (Catch.arm id (checks test err)) [] :: k

structure Different (g : File) (id : String) : Prop where
  vector : g.vector ≠ id
  plan : g.plan ≠ id
  keep : g.keep ≠ id

variable {c : Views} {g : File} {d : Owners} {q : State} {m out final : Memory} {x : Item}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
  {a : Input} {ptr : Saved} {cost j : Nat} {id : String} {code : Int} {test yes err : Expr}

theorem Different.copy (ok : Valid g a) : Different g g.copyCode := by
  have h := ok.distinct; simp at h
  exact ⟨h.2.1.2.2.2.1,h.1.2.2.2.2.1,h.2.2.2.2.1.1⟩

theorem Different.move (ok : Valid g a) : Different g g.moveCode := by
  have h := ok.distinct; simp at h
  exact ⟨h.2.1.2.2.2.2,h.1.2.2.2.2.2,h.2.2.2.2.1.2⟩

theorem Frame.handler (ok : Valid g a) (h : Frame c g d (some ptr) q m)
    (eq : ptr.pointer = x.loc) (ne : Different g id)
    (rollback : Grow.RolledBack m.enter out q.plan cost j code) :
    Handler g d.site q x (Catch.active m out id code) id code := by
  have rt := c.v.runtime h.valid
  have size : out.blocks.size = m.blocks.size+cost := rollback.effect.size
  have nz : out.blocks.size ≠ 0 := by have := h.order; omega
  refine ⟨(Catch.lookup ne.vector).trans (h.names ok).1,
    (Catch.lookup ne.plan).trans (h.names ok).2.1,?_,⟨_,_,Catch.parameter nz rt⟩⟩
  obtain ⟨lo,_,here⟩ := h.saved ptr rfl
  have lt := (Array.getElem?_eq_some_iff.mp here).choose
  have preserved : out.blocks[ptr.index]? = m.blocks[ptr.index]? :=
    rollback.effect.same _ lt (fun own => h.pointer_safe (x := ptr) rfl (.inr own))
  have loc : m.lookup g.keep = .ok (.loc ptr.loc) := by
    simp [Memory.lookup,h.scopes,Owners.named,binding,List.lookup]; rfl
  refine ⟨_,ptr.block g.keep,(Catch.lookup ne.keep).trans loc,?_⟩
  rw [← eq]
  exact Saved.slot (by omega) ((Catch.kept (by omega)).trans (preserved.trans here)) (Catch.runtime rt)

theorem Frame.resumed (spec : Spec p c) (h : Frame c g d (some ptr) q m)
    (rollback : Grow.RolledBack m.enter out q.plan cost j code)
    (plan : c.pv.live q.plan out) (step : Quiet (Catch.active m out id code) final 4) :
    Frame c g d (some ptr) q (Catch.cleaned m out final j) ∧
      (Catch.cleaned m out final j).blocks.size = m.blocks.size + (cost+5) := by
  have result := Catch.balance rollback.effect rollback.fresh rollback.error step
  have rt : (Catch.cleaned m out final j).constantFloor = none := by
    change m.constantFloor = none
    exact c.v.runtime h.valid
  have latest : c.pv.live q.plan (Catch.cleaned m out final j) := by
    refine c.pv.extend plan ?_ rt
    intro l lt owned
    have before : m.blocks.size ≤ j := rollback.fresh
    have ne : l ≠ j := by have := h.order; unfold Plan.owns at owned; omega
    exact (Dynamic.released_other _ ne).trans ((Catch.done_other (Nat.ne_of_lt lt)).trans
      ((step.same _ (by rw [Catch.size]; omega) _root_.id).trans (Catch.kept lt)))
  have valid := spec.shared.restore h.valid latest
    (fun l lt own => result.same l lt (spec.shared.disjoint h.valid l own))
  have added : Added m (Catch.cleaned m out final j) (cost+1+4) (q.touches d.site) q.dynamic :=
    ⟨result.scopes,result.size,result.dead,fun l lt ne =>
      result.same l lt (fun own => ne (.inr own)),fun l lo hi _ => result.holes l lo hi _root_.id⟩
  exact ⟨h.advance rfl added (fun _ own away => (away own).elim) (fun _ own away => (away own).elim)
    valid latest,result.size⟩

def testTail (test err : Expr) (j : Nat) (k : Code) :=
  Instr.choose test.info [.exec (.block [.ret (some err)])] [.exec .skip] :: Catch.finish j k

theorem caught (spec : Spec p c) (h : Frame c g d (some ptr) q m)
    (ord : Object.Ordinary k) (free : Free k)
    (rollback : Grow.RolledBack m.enter out q.plan cost j code)
    (live : c.v.live d.site q out) (plan : c.pv.live q.plan out)
    (room : m.blocks.size+cost+5 ≤ 2^31)
    (inspect : Observation p c d.site q b (Catch.active m out id code) test (.num 0) 4)
    (next : ∀ u, Frame c g d (some ptr) q u → u.blocks.size = m.blocks.size + (cost+5) →
      heap γ u ∗ c.loan γ d q b ∗ R ⊢ wp p (.live k [] u) w Φ) :
    heap γ out ∗ c.loan γ d q b ∗ Catch.rights γ j code ∗ R ⊢
      wp p (.live (.propagate (Catch.object j) :: waiting id test yes err k) [] out) w Φ := by
  have before : m.blocks.size ≤ j := rollback.fresh
  have order := h.order
  have nz : j ≠ 0 := by omega
  have size : out.blocks.size = m.blocks.size + cost := rollback.effect.size
  have positive : out.blocks.size ≠ 0 := by omega
  have rt := c.v.runtime h.valid
  let active := Catch.active m out id code
  have ready : c.v.live d.site q active :=
    c.v.extend live (fun _ lt _ => Catch.kept lt) (Catch.runtime rt)
  have budget : c.pv.live q.plan active :=
    c.pv.extend plan (fun _ lt _ => Catch.kept lt) (Catch.runtime rt)
  refine To.wp (Catch.enter (ss := checks test err) (id := id) (k := k) (vs := [])
    rollback.effect.scopes rollback.error nz (by omega) rfl) ?_
  refine To.wp (t := .live (.eval test :: testTail test err j k) [] active) (Segment.one rfl rfl) ?_
  apply BIBase.Entails.trans (Q := iprop(|==> (heap γ active ∗ c.loan γ d q b ∗
    Catch.localRights γ out.blocks.size code ∗ Catch.rights γ j code ∗ R)))
  · iintro ⟨W,V,E,F⟩
    imod Catch.ticket (x := code) (id := id) positive rt $$ W with ⟨W,L⟩
    imodintro
    unfold active
    iframe
  refine BIBase.Entails.trans (bupd_mono ?_) wp_update
  apply inspect (k := testTail test err j k) (.refl active _) ready budget ord
    (by simp [active]; omega)
  intro final _ _ step
  obtain ⟨curr,bound⟩ := h.resumed spec rollback plan step
  refine To.wp (t := .live (Catch.finish j k) [] final) ?_ ?_
  · refine To.step (u := .live (.exec .skip :: Catch.finish j k) [] final) rfl rfl ?_
    exact Exec.skip _ _
  apply (Catch.exit rollback.error step (free j)).wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,V,L,E,F⟩
  imod Catch.consume nz rt rollback.error step $$ [$W $L $E] with W
  imodintro
  have tail := next _ curr bound
  unfold Views.loan at tail
  iapply tail $$ [$W $V $F]

end Theseus.Library.Mini.Caller
