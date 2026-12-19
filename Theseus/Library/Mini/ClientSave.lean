import Theseus.Library.Mini.ClientSlot

/-! The local 'keep' captures the address of the first element while
both original sources, the budget and all vector permissions are live. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Saved
variable {c : Views} {g : File} {d : Owners} {q : State} {m u out : Memory} {x : Item}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
  {a : Input}

def capture (m : Memory) (x : Item) : Saved := ⟨m.blocks.size,x.loc⟩
def target (g : File) := readAddress g.vector (g.pos 10 25) (g.pos 10 26) (g.pos 10 31)
def init (g : File) (m : Memory) :=
  Instr.initLocal (target g).info ⟨g.keep,ptrTy,false⟩ ⟨m.blocks.size,0⟩

theorem beginSave (h : Frame c g d none q m) (room : m.blocks.size < 2^31) :
    To p (.live (.exec (save g) :: k) [] m)
      (.live (.eval (target g) :: init g m :: k) [] (destination g d q.plan m x)) := by
  refine Arguments.seq.trans (Segment.one ?_ rfl)
  change [startLocal ⟨g.keep,ptrTy,false⟩ (target g) k [] m] = _
  have small : ¬2147483648 ≤ m.blocks.size := Nat.not_le_of_lt room
  have enter : m.reserveLocal ⟨g.keep,ptrTy,false⟩ =
      .ok (destination g d q.plan m x,⟨m.blocks.size,0⟩) := by
    have eq : m = ⟨m.blocks,[d.named g q.plan none,{}]⟩ := congrArg (Memory.mk m.blocks) h.scopes
    conv => lhs; rw [eq]
    simp [Memory.reserveLocal,Memory.reserve,small]
    rfl
  unfold ptrTy at enter
  simp [target,readAddress,startLocal,arrayType,ptrTy,enter]
  rfl

theorem frame (spec : Spec p c) (h : Frame c g d none q m)
    (after : Quiet (destination g d q.plan m x) u 2)
    (commit : u.initScalar ⟨m.blocks.size,0⟩ (.ptr x.loc) = .ok out)
    (present : out.blocks[m.blocks.size]? = some (some ((capture m x).block g.keep))) :
    Frame c g d (some (capture m x)) q out ∧ out.blocks.size = m.blocks.size+3 := by
  obtain ⟨_,_,scopes,size,_,_,_,other⟩ := Memory.initScalar_effect commit
  have newSize : out.blocks.size = m.blocks.size+3 := by
    rw [size,after.size]; simp [destination]
  have rt : out.constantFloor = none := by
    simp only [Memory.constantFloor,scopes,after.scopes]; rfl
  have keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
    intro j lt
    rw [other j (Nat.ne_of_lt lt),after.same _ (by simp [destination]; omega) id,early lt]
  have order := h.order
  refine ⟨⟨h.ids,by omega,h.outside,c.v.extend h.valid (fun j lt _ => keep j lt) rt,
      c.pv.extend h.plan (fun j lt _ => keep j lt) rt,
      c.lv.extend h.first (fun j lt _ => keep j lt) rt,
      c.lv.extend h.second (fun j lt _ => keep j lt) rt,?_,scopes.trans after.scopes,
      (keep _ (by omega)).trans h.null,?_⟩,newSize⟩
  · intro z mem
    have hz : z = capture m x := (Option.mem_some_iff.mp mem).symm
    subst z
    exact ⟨h.order.2.2.2,fun dyn => Nat.lt_irrefl _ (spec.bound h.valid dyn),present⟩
  · intro j blk live
    rcases Nat.lt_trichotomy j m.blocks.size with lt|eq|gt
    · rw [keep j lt] at live
      rcases h.cover j blk live with v|l|r|⟨_,bad,_⟩
      · exact .inl v
      · exact .inr (.inl l)
      · exact .inr (.inr (.inl r))
      · cases bad
    · exact .inr (.inr (.inr ⟨_,rfl,eq⟩))
    · rw [other j (Nat.ne_of_gt gt)] at live
      have dead := after.retired j (by simp [destination]; omega)
        (Array.getElem?_eq_some_iff.mp live).choose
      cases dead.symm.trans live

theorem captureFirst (spec : Spec p c) (ok : Valid g a) (h : Frame c g d none q m)
    (view : q.Borrow 0 x) (ord : Object.Ordinary k) (room : m.blocks.size+3 ≤ 2^31)
    (next : ∀ out, Frame c g d (some (capture m x)) q out → out.blocks.size = m.blocks.size+3 →
      heap γ out ∗ c.loan γ d q b ∗ R ∗ (capture m x).rights γ ⊢ wp p (.live k [] out) w Φ) :
    heap γ m ∗ c.loan γ d q b ∗ R ⊢ wp p (.live (.exec (save g) :: k) [] m) w Φ := by
  let mid := destination g d q.plan m x
  have live : c.v.live d.site q mid :=
    c.v.extend h.valid (fun _ lt _ => early lt) rfl
  have plan : c.pv.live q.plan mid :=
    c.pv.extend h.plan (fun _ lt _ => early lt) rfl
  have name : mid.lookup g.vector = .ok (.loc d.site.loc) := by
    have ne := ok.distinct; simp at ne
    have old := (h.names ok).1
    simp only [mid,destination,Owners.named,binding,Memory.lookup,List.findSome?,List.lookup,
      beq_eq_false_iff_ne.mpr ne.2.1.2.2.1]
    simpa only [Memory.lookup,h.scopes,Owners.named,List.findSome?,List.lookup] using old
  apply (beginSave (x := x) h (by omega)).wp
  apply BIBase.Entails.trans (Q := iprop(|==> (heap γ mid ∗ c.loan γ d q b ∗ R ∗ tickets γ (held m.blocks.size))))
  · iintro ⟨W,V,F⟩
    imod place h x $$ W with ⟨W,S⟩
    imodintro
    iframe
  refine BIBase.Entails.trans (bupd_mono ?_) wp_update
  apply Observation.address (k := init g m :: k) spec name view (.refl mid _) live plan ord
    (by simp [mid,destination]; omega)
  intro u _ _ after
  have nz : m.blocks.size ≠ 0 := by have := h.order; omega
  have old : u.blocks[m.blocks.size]? = some (some (pending g.keep)) := by
    rw [after.same _ (by simp [mid,destination]) id]
    simp [mid,destination]
  obtain ⟨out,commit,here⟩ := Memory.initScalar_ready (a := ⟨m.blocks.size,0⟩) old nz rfl
    rfl rfl rfl (.ptr x.loc)
  obtain ⟨current,size⟩ := frame spec h after commit here
  obtain ⟨_,_,_,_,_,_,_,keep⟩ := Memory.initScalar_effect commit
  refine To.wp (t := .live k [] out) (Segment.one ?_ rfl) ?_
  · change [finishLocal (target g).info ⟨g.keep,ptrTy,false⟩ ⟨m.blocks.size,0⟩ k [.ptr x.loc] u] = _
    simp [finishLocal,pop,ptrTy,Bind.bind,Except.bind,checked,commit,Pure.pure,Except.pure]
  · refine BIBase.Entails.trans ?_ wp_update
    iintro ⟨W,V,F,S⟩
    have update := beginLife (γ := γ) (ptr := capture m x) nz old here keep (c.v.runtime current.valid)
    dsimp only [capture] at update
    imod update $$ [$W $S] with ⟨W,B⟩
    imodintro
    have tail := next out current size
    unfold Views.loan at tail
    dsimp only [capture] at tail
    iapply tail $$ [$W $V $F $B]

end Saved
theorem setCounter {c : Views} {g : File} {d : Owners} {q : State} {m : Memory}
    {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
    {a : Input} {pos : String} {n : Int} {arg : Expr} {z : Option Saved} {ch : Charge}
    (spec : Spec p c) (ok : Valid g a) (h : Frame c g d z q m)
    (rhs : Eval p arg m (.num n) m) (fits : Fits n)
    (next : ∀ out, Frame c g d z q out → out.blocks.size = m.blocks.size →
      heap γ out ∗ c.loan γ d q (b.replace ch n) ∗ R ⊢ wp p (.live k [] out) w Φ) :
    heap γ m ∗ c.loan γ d q b ∗ R ⊢ wp p (.live (.exec (assign g.plan pos ch arg) :: k) [] m) w Φ := by
  have step := spec.counters.assign (γ := γ) (b := b) (k := k) (vs := []) (i := place .int pos)
    ch h.plan (h.reference (s := pos) ok) rhs fits
  unfold assign
  unfold Views.loan usingPlan at *
  iintro ⟨W,⟨V,B⟩,F⟩
  iapply step w Φ iprop(c.v.own γ d.site q ∗ R) (fun e out word => by
    iintro ⟨W,⟨%facts,B⟩,V,F⟩
    obtain ⟨rfl,rfl,change,plan⟩ := facts
    simp only [resume,List.append_nil]
    iapply next out (h.charged spec change plan) change.size $$ [$W $V $B $F]) $$ [$W $B $V $F]

end Theseus.Library.Mini.Caller
