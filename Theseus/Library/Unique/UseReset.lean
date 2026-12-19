import Theseus.Library.Unique.Replace

/-! Reset an owner in the middle of a scope, framing every other owner.
A successful allocation adds one block before the two method temporaries. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m mid : Memory} {xs ys zs : List Item}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h r : Holding} {e : Expr}
  {s : Site} {f : File} {row : Nat} {x : Int}

theorem focus (before : xs.Perm (⟨s,h⟩ :: zs))
    (go : (∀ b ∈ zs, (Item.mk s h).Away b) → Goal p V γ m xs k post) :
    Goal p V γ m xs k post := by
  unfold Goal at *
  iintro ⟨W,H⟩
  ihave %ne := (perm V before).trans V.away_all $$ H
  iapply go ne $$ [$W $H]

theorem reset_rule (c : Context V rest m xs)
    (before : xs.Perm (⟨s,h⟩ :: zs)) (after : ys.Perm (⟨s,r⟩ :: zs))
    (names : lexical xs = lexical ys)
    (sc : mid.scopes = m.scopes) (size : m.blocks.size ≤ mid.blocks.size)
    (old : ∀ j : Nat, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
    (added : ∀ j, m.blocks.size ≤ j → j < mid.blocks.size → targetOf r = some j)
    (call : Rule γ p (.live (.eval e :: .drop :: k) [] m) m (V.own γ s h) (.drop :: k) []
      (replaced V γ mid s h r))
    (next : ∀ out : Memory, Context V rest out ys → out.blocks.size = mid.blocks.size + 2 →
      Goal p V γ out ys k post) :
    Goal p V γ m xs (.exec (.eval e) :: k) post := by
  refine focus before fun away => discard (call.frame (V.items γ zs)) ?_ ?_
  · exact perm V before
  intro exit out ev
  unfold replaced
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,valid,step⟩ := facts
  have run := next out (c.replace before after names away sc size old added step valid) step.size
  have back := perm (γ := γ) V after.symm
  rw [View.items] at back
  unfold Goal at run
  simp only [resume]
  ihave all := back $$ [$H $F]
  iapply dropped.wp run $$ [$W $all]

theorem fresh (spec : Spec p V) (c : Context V rest m xs)
    (before : xs.Perm (⟨s,h⟩ :: zs)) (after : ys.Perm (⟨s,some (m.blocks.size,x)⟩ :: zs))
    (names : lexical xs = lexical ys)
    (bound : m.lookup s.id = .ok (.loc s.loc)) (ordinary : Object.Ordinary k)
    (fits : Fits x) (room : m.blocks.size + 3 ≤ 2^31)
    (next : ∀ out : Memory, Context V rest out ys → out.blocks.size = m.blocks.size + 3 →
      Goal p V γ out ys k post) :
    Goal p V γ m xs (.exec (f.reset row s.id (some x)) :: k) post := by
  have valid : V.valid m s h := live_perm c.live before _ (.head _)
  have a := Dynamic.scalar_allocated x c.nz c.runtime
  have call := spec.reset.fresh (γ := γ) (k := .drop :: k) (vs := [])
    (i := info .void (f.atPos row 5)) (pos := f.atPos row 5)
    (u := info ty (f.atPos row 5) .lvalue) (o := info (.ptr .int) (f.atPos row 13))
    (fun _ _ => ordinary _ _) valid bound c.runtime rfl (eval_lit (pos := f.atPos row 21) fits) room
  refine reset_rule c before after names a.scopes (by rw [a.size]; omega) a.prior ?_ call ?_
  · intro j lo hi
    rw [a.size] at hi
    exact congrArg some (by omega : m.blocks.size = j)
  · intro out c' size
    rw [a.size] at size
    exact next out c' size

theorem clear (spec : Spec p V) (c : Context V rest m xs)
    (before : xs.Perm (⟨s,h⟩ :: zs)) (after : ys.Perm (⟨s,none⟩ :: zs))
    (names : lexical xs = lexical ys)
    (bound : m.lookup s.id = .ok (.loc s.loc)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ out : Memory, Context V rest out ys → out.blocks.size = m.blocks.size + 2 →
      Goal p V γ out ys k post) :
    Goal p V γ m xs (.exec (f.reset row s.id none) :: k) post := by
  have valid : V.valid m s h := live_perm c.live before _ (.head _)
  have call := spec.reset.clear (γ := γ) (k := .drop :: k) (vs := [])
    (i := info .void (f.atPos row 5)) (pos := f.atPos row 5)
    (u := info ty (f.atPos row 5) .lvalue)
    (fun _ _ => ordinary _ _) valid bound (eval_null (pos := f.atPos row 13)) room
  exact reset_rule c before after names rfl (Nat.le_refl _) (fun _ _ => rfl)
    (by intros; omega) call next

end Theseus.Library.Unique.Caller
