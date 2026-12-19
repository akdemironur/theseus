import Theseus.Applications.OwnerLedger

/-! Frame an arbitrary number of untouched declarations. This joins
a possible fresh allocation with the receiver postcondition, including
reassignment to an empty source and disposal of a displaced asset. -/
noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m mid out : Memory} {rest : List Scope}
  {xs ys zs old new : List Item} {n a cost : Nat} {W : Nat → Prop} {q : Point}
  {h r : Holding} {s d : Site} {x : Int} {j : Nat}

theorem stable (c : Frame (interface V) xs rest n m)
    (post : Unique.Post m out cost (fun _ => False) none) :
    Frame (interface V) xs rest (n+cost) out := by
  refine c.update (old := []) (new := []) (tail := xs) (.refl _) (.refl _) ?_
    (post.scopes.trans c.scopes) (by simpa [Memory.constantFloor,post.scopes] using c.runtime)
    ⟨by simp,post.size,fun j lt _ => post.other j lt id (by simp),?_,?_⟩
  · rintro _ ⟨_,mem,_⟩
    cases mem
  · rintro _ ⟨_,mem,_⟩
    cases mem
  · intro j b lo live
    cases live.symm.trans (post.retired j lo (Array.getElem?_eq_some_iff.mp live).choose)

theorem changed (c : Frame (interface V) xs rest n m)
    (first : xs.Perm (old ++ zs)) (last : ys.Perm (new ++ zs)) (names : lexical xs = lexical ys)
    (apart : Separate (interface V) old zs)
    (scopes : mid.scopes = m.scopes) (size : mid.blocks.size = m.blocks.size + a)
    (prior : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
    (extra : ∀ j, m.blocks.size ≤ j → j < mid.blocks.size → owns new j)
    (post : Unique.Post mid out cost W q)
    (live : V.liveItems out new) (touch : ∀ j, W j ∨ q = some j → owns old j)
    (kept : ∀ j, owns old j → owns new j ∨ q = some j) :
    Frame (interface V) ys rest (n+(a+cost)) out := by
  have sc : out.scopes = lexical ys :: rest := by
    rw [post.scopes,scopes,← names]
    exact c.scopes
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,post.scopes,scopes] using c.runtime
  refine c.update first last apart sc rt
    ⟨live,by rw [post.size,size,Nat.add_assoc],?_,?_,?_⟩
  · intro j lt outside
    exact (post.other j (by omega) (fun e => outside (touch _ (.inl e)))
      (fun e => outside (touch _ (.inr e)))).trans (prior _ lt)
  · intro j was
    exact (kept j was).imp_right (post.freed _)
  · intro j b lo alive
    refine extra j lo (Nat.lt_of_not_ge fun ge => ?_)
    cases alive.symm.trans (post.retired j ge (Array.getElem?_eq_some_iff.mp alive).choose)

theorem replaceFrame (c : Frame (interface V) xs rest n m)
    (first : xs.Perm (⟨s,h⟩ :: zs)) (last : ys.Perm (⟨s,r⟩ :: zs)) (names : lexical xs = lexical ys)
    (apart : Separate (interface V) [⟨s,h⟩] zs)
    (scopes : mid.scopes = m.scopes) (size : mid.blocks.size = m.blocks.size + a)
    (prior : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
    (extra : ∀ j, m.blocks.size ≤ j → j < mid.blocks.size → targetOf r = some j)
    (post : Unique.Post mid out 2 (· = s.member) (targetOf h)) (valid : V.valid out s r) :
    Frame (interface V) ys rest (n+(a+2)) out := by
  refine changed (new := [⟨s,r⟩]) c first last names apart scopes size prior
    (fun j lo hi => ⟨_,.head _,.inr (extra j lo hi)⟩) post
    (by simpa [View.liveItems] using valid) ?_ ?_
  · intro j moved
    exact ⟨_,.head _,moved.imp_left (fun e => .inr e)⟩
  · intro j was
    simp only [owns, List.mem_singleton, exists_eq_left, Item.owns] at was ⊢
    exact was.imp_left (fun e => .inl e)

theorem assignFrame (c : Frame (interface V) xs rest n m)
    (first : xs.Perm (⟨s,h⟩ :: ⟨d,r⟩ :: zs)) (last : ys.Perm (⟨s,r⟩ :: ⟨d,none⟩ :: zs))
    (names : lexical xs = lexical ys) (apart : Separate (interface V) [⟨s,h⟩,⟨d,r⟩] zs)
    (post : Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h))
    (dst : V.valid out s r) (src : V.valid out d none) :
    Frame (interface V) ys rest (n+5) out := by
  refine changed (a := 0) (new := [⟨s,r⟩,⟨d,none⟩]) c first last names apart rfl rfl
    (fun _ _ => rfl) (fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim) post
    (by simpa [View.liveItems] using And.intro dst src) ?_ ?_
  · rintro j ((w|w)|w)
    · exact ⟨_,.head _,.inl (.inr w)⟩
    · exact ⟨_,.tail _ (.head _),.inl (.inr w)⟩
    · exact ⟨_,.head _,.inr w⟩
  · intro j was
    simp only [owns_cons, Item.owns] at was ⊢
    rcases was with (w|w)|(w|w)|w
    · exact .inl (.inl (.inl w))
    · exact .inr w
    · exact .inl (.inr (.inl (.inl w)))
    · exact .inl (.inl (.inr w))
    · exact .inl (.inr (.inr w))

end Theseus.Applications.Owning
