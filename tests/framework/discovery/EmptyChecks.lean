import EmptyExtensions

/-! Check concrete argument order, exact retirement and a nonzero
    empty result independently of the discovery annotations. -/
namespace EmptyChecks
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Query (fn : String) (slots : Nat) (domain : List Int → Int → Prop)
    (answer : List Int → Int → Nat) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (key : Int)
    (i : Info) (ptr len arg : Expr),
    domain xs key → m.blocks.size + slots ≤ 2^31 →
    m.constantFloor = none → a.block < m.blocks.size → (xs ≠ [] → Range m a xs.length) →
    Eval Demo.program ptr m (.ptr a) m → Eval Demo.program len m (.num xs.length) m →
    Eval Demo.program arg m (.num key) m →
    Expression γ Demo.program (.call i fn [ptr,len,arg]) m (slice γ a g xs)
      (fun e out events => iprop(⌜e = .value (.num (answer xs key)) ∧
        Fits (answer xs key) ∧ events = [] ∧ Footprint m out a slots ∧
        (xs = [] → ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)⌝ ∗ slice γ a g xs))

private theorem project {d : Definition Demo.program} {slots : Nat}
    {domain : List Int → Int → Prop} {answer : List Int → Int → Nat}
    (proof : Nullable Demo.program d.key
      (Scalar.layoutOf d fun a n k => [.ptr a,.int n,.int k]) domain slots
      (fun xs k a v => outside (fun _ _ _ => False) xs k a ∧ a = xs ∧ v = .num (answer xs k)))
    :
    Query d.key slots domain answer := by
  intro γ m a g xs key i ptr len arg valid room runtime within range data size value k vs
  have args : List.Forall₂ (fun e v => Eval Demo.program e m v m) [ptr,len,arg]
      ((Scalar.layoutOf d (fun b n x => [.ptr b,.int n,.int x]) a xs.length key).map Scalar.Arg.value) :=
    .cons data (.cons size (.cons value .nil))
  refine (proof.call γ m a g xs key i _ args runtime within range valid room k vs).consequence .rfl ?_
  intro exit out ev
  iintro ⟨%ys,%v,%facts,X⟩
  obtain ⟨rfl,⟨_,rfl,rfl⟩,ty,_,rfl,f,same⟩ := facts
  rcases ty with h | ⟨z,h,fit⟩
  · cases h
  cases h
  iframe X
  ipureintro
  exact ⟨rfl,fit,rfl,f,same⟩

theorem lower : Query "_Z11lower_boundPKiii" 6
    (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
    (fun xs k => xs.findIdx (fun x => decide (k ≤ x))) :=
  project (d := IndependentCut.selected) EmptyExtensions.lowerBound

theorem count : Query "_Z11count_equalPKiii" 5
    (fun xs _ => xs.length ≤ 2147483647) (fun xs k => xs.count k) :=
  project (d := IndependentCount.selected) EmptyExtensions.countEqual

def zero : Scalar.View := ⟨{},Addr.null,[],rfl,by decide,by simp⟩

theorem unallocated (n : Nat) (m : Memory) : ¬ Range m Addr.null n :=
  fun h => h.nz rfl

/-- The caller can keep an arbitrary operand suffix and continuation. -/
def AtNull (p : Program) (fn : String) (slots : Nat) (order : List Nat)
    (args : Int → Stack) (answer : Int) : Prop :=
  ∀ (key : Int) (i : Info) (k : Code) (vs : Stack), ∃ out, Footprint {} out Addr.null slots ∧
    out.blocks[0]? = some none ∧
    To p (.live (.invoke i fn order :: k) (args key ++ vs) {}) (.live k (.num answer :: vs) out)

theorem lowerAtNull : AtNull Demo.program "_Z11lower_boundPKiii" 6 [0,1,2]
    (fun x => [.num x,.num 0,.ptr Addr.null]) 0 := by
  intro x i k vs
  obtain ⟨v,out,⟨_,_,h⟩,_,f,path⟩ := EmptyExtensions.lowerBound.empty zero x rfl
    ⟨by decide,.nil⟩ (by decide) i k vs [0,1,2] (.num x :: .num 0 :: .ptr Addr.null :: vs) rfl
  subst v
  exact ⟨out,f.visible,(f.same 0 (by decide)).symm,path⟩

theorem countAtNull : AtNull Demo.program "_Z11count_equalPKiii" 5 [2,0,1]
    (fun x => [.num 0,.ptr Addr.null,.num x]) 0 := by
  intro x i k vs
  obtain ⟨v,out,⟨_,_,h⟩,_,f,path⟩ := EmptyExtensions.countEqual.empty zero x rfl
    (Nat.zero_le _) (by decide) i k vs [2,0,1] (.num 0 :: .ptr Addr.null :: .num x :: vs) rfl
  subst v
  exact ⟨out,f.visible,(f.same 0 (by decide)).symm,path⟩

theorem uniformAtNull : AtNull Demo.Transfer.program "_Z7uniformiiPKi" 5 [0,1,2]
    (fun x => [.ptr Addr.null,.num x,.num 0]) 1 := by
  intro x i k vs
  obtain ⟨v,out,⟨_,_,h⟩,_,f,path⟩ := EmptyExtensions.uniform.empty zero x rfl
    (Nat.zero_le _) (by decide) i k vs [0,1,2] (.ptr Addr.null :: .num x :: .num 0 :: vs) rfl
  subst v
  exact ⟨out,f.visible,(f.same 0 (by decide)).symm,path⟩

#print axioms lower
#print axioms count
#print axioms unallocated
#print axioms lowerAtNull
#print axioms countAtNull
#print axioms uniformAtNull

end EmptyChecks
