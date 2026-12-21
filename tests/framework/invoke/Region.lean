import OwnerLifetime
import Theseus.Framework.InvokeCompose

/-! A two-handle lexical region. Allocation order, layout, value,
constructor charge, frame, argument order, event identifiers and source
locations are arbitrary. Every old address is protected by the lower
bounds. Every new address needs either ownership or a retirement proof. -/
noncomputable section
namespace InvokeCases.Region
open Theseus Theseus.Library Theseus.Framework.Invoke Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
open Owner.Client (localAt scope disposed Active Ops)
local bi (IProp CppGF)

structure Fresh (m : Memory) (s d : Unique.Site) (j cost : Nat) : Prop where
  separate : s.root ≠ d.root
  src : m.blocks.size ≤ s.root
  dst : m.blocks.size ≤ d.root
  first : m.blocks.size ≤ s.member
  second : m.blocks.size ≤ d.member
  target : m.blocks.size ≤ j
  boundS : s.root < m.blocks.size + cost
  boundD : d.root < m.blocks.size + cost

structure Entered (b : Owner.Names) (W : Owner.View) (m out : Memory)
    (s d : Unique.Site) (j cost : Nat) : Prop where
  left : localAt out s
  right : localAt out d
  full : W.supports out s (some j)
  empty : W.supports out d none
  scopes : out.scopes = scope b s d :: m.scopes
  size : out.blocks.size = m.blocks.size + cost
  prior : ∀ i, i < m.blocks.size → out.blocks[i]? = m.blocks[i]?
  retired : ∀ i, m.blocks.size ≤ i → i < out.blocks.size →
    ¬ s.ownsBlock i → ¬ d.ownsBlock i → i ≠ j → out.blocks[i]? = some none

variable {p : Program} {b : Owner.Names} {W : Owner.View}
  {m mid opened out cleaned : Memory} {k : Code} {vs : Stack} {γ : GName}
  {s d : Unique.Site} {j cost : Nat}

def writes (s d : Unique.Site) (i : Nat) := i = s.member ∨ i = d.member

theorem retire (f : Fresh m s d j cost) (h : Entered b W m opened s d j cost)
    (change : Changes opened mid 1 (writes s d))
    (dropD : Unique.Destroyed d (some j) mid cleaned)
    (dropS : Unique.Destroyed s none cleaned out) :
    out.leave = {out with scopes := m.scopes} ∧
    Changes m {out with scopes := m.scopes} (cost+3) (fun _ => False) := by
  obtain ⟨_,sr,dr,sm,dm,point,bs,bd⟩ := f
  have before := h.size
  have moved := change.size
  have last := dropD.size
  have size : out.blocks.size = m.blocks.size+(cost+3) := by
    rw [dropS.size,last,moved,before,Nat.add_assoc]
    omega
  have same (i : Nat) (lt : i < m.blocks.size) : out.blocks[i]? = m.blocks[i]? := by
    rw [dropS.other i (by omega) (by simp [Unique.Site.ownsBlock]; omega),
      dropD.other i (by omega) (by simp [Unique.Site.ownsBlock]; omega),
      change.same i (by omega) (by simp [writes]; omega)]
    exact h.prior _ lt
  have dead (i : Nat) (lo : m.blocks.size ≤ i) (hi : i < out.blocks.size) :
      out.blocks[i]? = some none := by
    rw [dropS.size] at hi
    by_cases source : s.ownsBlock i
    · exact dropS.expired i (.inl source)
    by_cases fresh : i = cleaned.blocks.size
    · exact fresh.symm ▸ dropS.retired
    rw [dropS.other i (by omega) (by simp [source])]
    by_cases receiver : d.ownsBlock i
    · exact dropD.expired i (.inl receiver)
    by_cases target : i = j
    · exact dropD.expired i (.inr (congrArg some target.symm))
    by_cases next : i = mid.blocks.size
    · exact next.symm ▸ dropD.retired
    rw [dropD.other i (by omega) (not_or.mpr ⟨receiver,fun eq => target (Option.some.inj eq.symm)⟩)]
    by_cases old : i < opened.blocks.size
    · exact change.dead i (h.retired _ lo old source receiver target)
    exact change.retired i (by omega) (by omega)
  constructor
  · have sc := dropS.scopes.trans (dropD.scopes.trans (change.scopes.trans h.scopes))
    have expired (i : Nat) (gone : out.blocks[i]? = some none) :
        Memory.retire out.blocks.size out.blocks i = out.blocks := by
      cases out.blocks.size <;> simp [Memory.retire,gone]
    have dest := dead d.root dr (by omega)
    have src := dead s.root sr (by omega)
    simp only [Memory.leave,sc,scope,List.foldl_cons,List.foldl_nil,dest,src,
      Memory.expire,expired _ dest,expired _ src]
  · exact ⟨rfl,size,dead,fun i hb => (same i (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,
      fun i blk hb => ⟨blk.cells,(same i (Array.getElem?_eq_some_iff.mp hb).choose).trans hb⟩,
      fun i lt _ => same i lt⟩

theorem leave (active : Active W) (left : W.supports mid s none)
    (right : W.supports mid d (some j)) (sc : mid.scopes = scope b s d :: m.scopes) :
    To p (.live (.leave :: k) vs mid)
      (.live (.destroy b.destroy (.loc d.loc) :: .destroy b.destroy (.loc s.loc) ::
        .expire :: k) vs mid) := by
  obtain ⟨_,l,ls⟩ := active.root left
  obtain ⟨_,r,rs⟩ := active.root right
  have eq (t : Unique.Site) : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change ((t.root == t.root) && true) = true
    simp
  have actions : mid.actions = [(b.destroy,.loc d.loc),(b.destroy,.loc s.loc)] := by
    simp only [Memory.actions,sc,scope,
      show s.loc.block = s.root by rfl,show d.loc.block = d.root by rfl,
      l,r,Option.join,Option.bind,id,Option.any,ls,rs,List.filter_cons,List.filter_nil]
    change Memory.interleaveExits [d.root,s.root]
      [(b.destroy,.loc d.loc),(b.destroy,.loc s.loc)] = _
    simp only [Memory.interleaveExits,eq,↓reduceIte]
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode mid ++ k) _ _] = _
  rw [cleanupCode,actions]
  rfl

theorem close (ops : Ops p b W) (active : Active W)
    (destroy : Owner.Destroy p b.destroy W) (f : Fresh m s d j cost)
    (h : Entered b W m opened s d j cost) (change : Changes opened mid 1 (writes s d))
    (left : W.supports mid s none) (right : W.supports mid d (some j))
    (rt : m.constantFloor = none) (room : mid.blocks.size + 2 ≤ 2^31) (x : Int) :
    Rule γ p (.live (.leave :: k) vs mid) mid
      iprop(W.own γ s none ∗ W.own γ d (some (j,x))) k vs
        (restored m (cost+3) (disposed b s d)) := by
  intro prior post frame next
  apply (leave active left right (change.scopes.trans h.scopes)).wp
  let code := Instr.destroy b.destroy (.loc s.loc) :: .expire :: k
  have begin := destroy γ mid d (some (j,x)) code vs right (by omega)
  refine BIBase.Entails.trans ?_ ((begin.frame (W.own γ s none)) prior post frame ?_)
  · iintro ⟨H,⟨S,D⟩,F⟩
    iframe
  intro e cleaned ev
  iintro ⟨H,⟨%facts,S⟩,F⟩
  obtain ⟨rfl,rfl,dropD⟩ := facts
  have safe : W.supports cleaned s none := by
    apply ops.frame left
    intro i lt own
    apply dropD.other _ lt
    rcases own with own|bad
    · exact active.apart left right f.separate own
    · contradiction
  have size := dropD.size
  have last := destroy γ cleaned s none (.expire :: k) vs safe (by omega)
  simp only [resume,code]
  iapply last _ post frame (fun e out ev => by
    iintro ⟨H,%facts,F⟩
    obtain ⟨rfl,rfl,dropS⟩ := facts
    obtain ⟨leaving,returned⟩ := retire f h change dropD dropS
    have path : To p (.live (.expire :: k) vs out)
        (.live k vs {out with scopes := m.scopes}) := by
      rw [← leaving]
      exact Segment.one rfl rfl
    have keep : heap γ out ⊢ heap γ {out with scopes := m.scopes} :=
      heap.transport (fun _ _ h => h) rt
    have done := next .fall {out with scopes := m.scopes} (disposed b s d)
    simp only [resume,restored,disposed,List.append_assoc,List.cons_append,List.nil_append] at done ⊢
    ihave H := keep $$ H
    iapply path.wp done $$ [$H $F]
    ipureintro
    exact ⟨trivial,trivial,returned⟩) $$ [$H $S $F]

end InvokeCases.Region
