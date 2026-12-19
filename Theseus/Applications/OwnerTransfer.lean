import Theseus.Applications.OwnerDeclare

/-! One-source constructions leave all other owners in place. Both the
direct conversion and the release-then-adopt call reassemble the local
stack in its original order after prepending the fresh destination. -/
noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {mid out : Memory} {rest : List Scope}
  {xs ys zs : List Item} {n a cost : Nat} {W : Nat → Prop}
  {s : Site} {h : Holding} {f : Fresh} {i l o k u : Info} {id src : String}

theorem handed (c : Frame (interface V) xs f.rest n f.before)
    (cut : Focus src ⟨s,h⟩ ⟨s,none⟩ xs zs zs ys)
    (apart : Separate (interface V) [⟨s,h⟩] zs) (names : lexical xs = lexical ys)
    (installed : Created f mid out cost W)
    (active : V.valid out (f.site mid) h) (empty : V.valid out s none)
    (count : mid.blocks.size = f.bs.size + a)
    (same : ∀ j, j < f.bs.size → j ≠ s.member → out.blocks[j]? = f.bs[j]?)
    (holes : ∀ j, f.bs.size < j → j < mid.blocks.size → out.blocks[j]? = some none) :
    Frame (interface V) (⟨f.site mid,h⟩::ys) f.rest (n+(a+cost)) out := by
  refine declaration (new := [⟨s,none⟩]) c cut.before cut.after apart installed active
    (by simpa [View.liveItems] using empty) names count ?_ ?_ ?_
  · intro j lt outside
    exact same _ lt (fun eq => outside ⟨_,.head _,.inl (.inr eq)⟩)
  · intro j own
    simp only [owns,List.mem_singleton,exists_eq_left,Item.owns] at own
    rcases own with w|w
    · exact ⟨_,.tail _ (.head _),.inl w⟩
    · exact ⟨_,.head _,.inr w⟩
  · intro j b lo hi alive
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · exact ⟨_,.head _,.inl (.inl eq.symm)⟩
    · cases alive.symm.trans (holes j lt hi)

theorem move (call : Move p V)
    (cut : Focus src ⟨s,h⟩ ⟨s,none⟩ xs zs zs ys)
    (found : selected src s xs) (names : lexical xs = lexical ys)
    (ne : src ≠ id) (type : i.ty = Unique.ty) (cast : l.ty = Unique.ty)
    (space : n+5 ≤ 2^31) :
    Command (interface V) p xs n
      (.seq [.decl ⟨id,Unique.ty,false⟩ (.construct i moveName [.cast l "NoOp" (.var k src)])])
      (⟨⟨id,n,n+1⟩,h⟩::ys) 5 := by
  intro m rest γ code c ordinary
  let f := destination m xs rest id
  have eq : f.before = m := before c id
  have ok : Frame (interface V) xs f.rest n f.before := by rw [eq]; exact c
  have bound : f.destination.lookup src = .ok (.loc s.loc) := shadow id found ne
  have source : V.valid f.before s h := valid ok cut.before
  have rule := call.declare (γ := γ) (f := f) (k := code) (vs := []) type
    (moved (l := k) bound cast) source ok.runtime ordinary
    (show m.blocks.size + 5 ≤ 2^31 by rwa [c.size])
  rw [eq] at rule
  apply Rule.inspect (distinct (us := [⟨s,h⟩]) (ys := zs) c cut.before)
  intro apart
  refine Rule.consequence (rule.frame (V.items γ zs)) (arrange V cut.before) ?_
  intro exit out w
  have back := arrange (γ := γ) V cut.after.symm
  rw [View.items] at back
  have site : f.site f.destination = ⟨id,n,n+1⟩ := by
    simp [Fresh.site,Fresh.destination,f,destination,c.size]
  unfold result
  iintro ⟨⟨%facts,A,H⟩,T⟩
  obtain ⟨rfl,rfl,post,now,old⟩ := facts
  have count : f.destination.blocks.size = f.bs.size + 1 := Array.size_push _
  have after := handed ok cut apart names post now old count
    (fun j lt ne => (post.other _ (by omega) (Nat.ne_of_lt lt) ne).trans (f.prior lt))
    (fun j lo hi => by omega)
  rw [site] at after
  dsimp only [interface,View.items]
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,after⟩
  rw [← site]
  iframe A
  iapply back $$ [$H $T]

theorem take (spec : Spec p V)
    (cut : Focus src ⟨s,h⟩ ⟨s,none⟩ xs zs zs ys)
    (found : selected src s xs) (names : lexical xs = lexical ys)
    (ne : src ≠ id) (type : i.ty = Unique.ty) (ty : l.ty = .ptr Unique.ty)
    (space : n+6 ≤ 2^31) :
    Command (interface V) p xs n
      (.seq [.decl ⟨id,Unique.ty,false⟩ (.construct i adoptName
        [.call o releaseName [.unary l "&" false (.var k src)]])])
      (⟨⟨id,n,n+3⟩,h⟩::ys) 6 := by
  intro m rest γ code c ordinary
  let f := destination m xs rest id
  have eq : f.before = m := before c id
  have ok : Frame (interface V) xs f.rest n f.before := by rw [eq]; exact c
  have bound : f.destination.lookup src = .ok (.loc s.loc) := shadow id found ne
  have source : V.valid f.before s h := valid ok cut.before
  have rule := spec.readopt (γ := γ) (o := o) (f := f) (k := code) (vs := []) type
    (addr (l := k) bound (V.reserve source).1 ty) source ok.runtime ordinary
    (show m.blocks.size + 6 ≤ 2^31 by rwa [c.size])
  rw [eq] at rule
  apply Rule.inspect (distinct (us := [⟨s,h⟩]) (ys := zs) c cut.before)
  intro apart
  refine Rule.consequence (rule.frame (V.items γ zs)) (arrange V cut.before) ?_
  intro exit out w
  have back := arrange (γ := γ) V cut.after.symm
  rw [View.items] at back
  unfold transferred result
  iintro ⟨⟨%mid,%facts,A,H⟩,T⟩
  obtain ⟨rfl,rfl,step,post,now,old⟩ := facts
  have size : f.destination.blocks.size = f.bs.size + 1 := Array.size_push _
  have count : mid.blocks.size = f.bs.size + 3 := by rw [step.size,size]
  have site : f.site mid = ⟨id,n,n+3⟩ := by
    simp only [Fresh.site,count]
    simp [f,destination,c.size]
  have after := handed ok cut apart names post now old count
    (fun j lt ne => (post.other _ (by omega) (Nat.ne_of_lt lt) (fun contra => contra)).trans
      ((step.other j (by omega) ne (by simp)).trans (f.prior lt)))
    (fun j lo hi => (post.other _ hi (Nat.ne_of_gt lo) (fun contra => contra)).trans
      (step.retired _ (by omega) hi))
  rw [site] at after
  dsimp only [interface,View.items]
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,after⟩
  rw [← site]
  iframe A
  iapply back $$ [$H $T]

end Theseus.Applications.Owning
