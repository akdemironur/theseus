import Theseus.Library.Unique.Return
import Theseus.Library.Reverse.ClientArray

/-! Public statement rules for a stack of owned locals. The continuation
gets fresh identities, the new context and the exact increase in store size. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Goal (p : Program) (V : View) (γ : GName) (m : Memory) (xs : List Item)
    (k : Code) (post : Logic.Post) :=
  iprop(heap γ m ∗ V.items γ xs ⊢ wp p (.live k [] m) [] post)

variable {p : Program} {V : View} {γ : GName} {m : Memory} {xs ys : List Item}
  {rest : List Scope} {post : Logic.Post} {k : Code} {x : Int} {pos : String}
  {s : Site} {f : File} {row col : Nat} {id : String}

theorem eval_lit (fits : Fits x) : Eval p (lit pos x) m (.num x) m := by
  rw [← Automatic.Site.literal_int pos fits]
  exact .lit

theorem perm (V : View) (pr : xs.Perm ys) :
    V.items γ xs ⊢ V.items γ ys := by
  induction pr with
  | nil => iintro H; iexact H
  | cons a _ ih =>
    simp only [View.items]
    iintro ⟨H,T⟩
    iframe H
    iapply ih $$ T
  | swap =>
    simp only [View.items]
    iintro ⟨H,G,T⟩
    iframe
  | trans _ _ ih jh => exact ih.trans jh

theorem check (spec : Spec p V) (c : Context V rest m xs)
    (bound : m.lookup s.id = .ok (.loc s.loc)) (pr : xs.Perm (⟨s,none⟩ :: ys))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out : Memory, Context V rest out xs → out.blocks.size = m.blocks.size + 1 →
      Goal p V γ out xs k post) :
    Goal p V γ m xs (.exec (f.check row col s.id x) :: k) post := by
  let reject := Stmt.block [.ret (some (lit (f.atPos row (col+27)) x))]
  have live := c.live ⟨s,none⟩ (pr.mem_iff.mpr (.head _))
  have rule := check_get (pos := f.atPos row col) (value := f.atPos row (col+11)) (reject := reject)
    (γ := γ) (vs := []) spec.get live.1 bound ordinary room c.zero
  have go := perm (γ := γ) V pr
  have back := perm (γ := γ) V pr.symm
  rw [View.items] at go back
  unfold Goal
  refine BIBase.Entails.trans ?_ ((rule.frame (V.items γ ys)).use ?_)
  · iintro ⟨W,H⟩
    ihave H := go $$ H
    iframe
  intro e out ev
  unfold sameRead
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,_,step⟩ := facts
  simp only [resume,List.nil_append]
  ihave all := back $$ [$H $F]
  unfold Goal at next
  iapply next out (c.read step) step.size $$ [$W $all]

theorem make (spec : Spec p V) (c : Context V rest m xs)
    (fits : Fits x) (room : m.blocks.size + 5 ≤ 2^31)
    (next : ∀ (out : Memory) (s : Site) (j : Nat), s.id = id →
      Context V rest out (⟨s,some (j,x)⟩::xs) → out.blocks.size = m.blocks.size + 5 →
      Goal p V γ out (⟨s,some (j,x)⟩::xs) k post) :
    Goal p V γ m xs (.exec (f.make row col id x) :: k) post := by
  let dest : Fresh := ⟨m.blocks,id,lexical xs,rest⟩
  have start : dest.before = m := c.before id
  have prior : Context V dest.rest dest.before xs := by rw [start]; exact c
  have rule := spec.adopt.fresh (f := dest) (γ := γ) (k := k) (vs := [])
    (i := info ty (f.atPos row col)) (o := info (.ptr .int) (f.atPos row (col+2)))
    rfl rfl (eval_lit (pos := f.atPos row (col+10)) fits) prior.nz prior.runtime room
  rw [start] at rule
  unfold Goal
  refine BIBase.Entails.trans ?_ ((rule.frame (V.items γ xs)).use ?_)
  · iintro ⟨W,F⟩; iframe
  intro e out ev
  unfold created
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,step,valid⟩ := facts
  simp only [resume,List.nil_append]
  have after := prior.make step valid
  have size : out.blocks.size = m.blocks.size + 5 := by
    rw [step.size]
    simp [initialized,Dynamic.install,Fresh.destination,dest]
  have use := next out _ _ rfl after size
  unfold Goal at use
  rw [View.items] at use
  unfold initialValue at *
  iapply use $$ [$W $H $F]

end Theseus.Library.Unique.Caller
