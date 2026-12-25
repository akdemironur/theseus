import Theseus.Framework.Automatic.Read
import Theseus.Framework.Automatic.Ledger
import Theseus.Library.Unique.Readopt

/-! Adapter to the public ownership contract. No implementations,
programs, source facts or caller-specific traces are needed. -/
noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

def interface (V : View) : Ledger Item where
  valid m a := V.valid m a.site a.held
  support := Item.owns
  scope := lexical
  resources := V.items
  blank := rfl
  unit _ := rfl
  bound := fun h w => Item.bound h w
  present := by
    intro m a j ok support
    rcases support with inside|eq
    · exact V.present ok.1 inside
    · have active : Target m (some j) := eq ▸ ok.2
      obtain ⟨b,h,_⟩ := active
      exact ⟨_,h.present⟩
  preserve := fun h same _ _ => V.keep h same

variable {p : Program} {V : View} {γ : GName} {m out : Memory} {rest : List Scope}
  {xs ys us vs zs : List Item} {n cost : Nat} {s d : Site} {h r : Holding}
  {j : Nat} {a b : Item} {id : String} {i l k : Info}

theorem cleanup (destroy : Destroy p V) : Cleanup (interface V) p xs xs.length := by
  intro m rest γ k vs live scopes rt room
  refine Rule.consequence (destroy.leave live scopes rt room) ?_ ?_
  · exact BIBase.Entails.rfl
  intro exit out word
  iintro %facts
  obtain ⟨rfl,_,mid,cleared,rfl⟩ := facts
  ipureintro
  exact ⟨rfl,rfl,cleared.size,cleared.other,fun _ _ => cleared.survivor⟩

theorem arrange (V : View) (pr : xs.Perm ys) :
    V.items γ xs ⊢ V.items γ ys := by
  induction pr with
  | nil => iintro H; iexact H
  | cons _ _ ih => exact sep_mono_right ih
  | swap =>
    simp only [View.items]
    iintro ⟨H,G,T⟩
    iframe
  | trans _ _ ih jh => exact ih.trans jh

theorem separated (ok : ∀ a ∈ xs ++ ys, V.valid m a.site a.held) :
    V.items γ (xs ++ ys) ⊢ ⌜Separate (interface V) xs ys⌝ := by
  induction xs with
  | nil =>
    iintro _
    ipureintro
    rintro j ⟨a,mem,_⟩
    cases mem
  | cons a xs ih =>
    have head := ok a (.head _)
    have tail : ∀ b ∈ xs ++ ys, V.valid m b.site b.held := fun b hb => ok b (.tail _ hb)
    rw [List.cons_append]
    iintro H
    ihave %dis := V.away_all (a := a) (xs := xs ++ ys) $$ H
    simp only [View.items]
    icases H with ⟨-,T⟩
    ihave %others := ih tail $$ T
    ipureintro
    rintro j ⟨x,hx,owned⟩ ⟨y,hy,taken⟩
    rcases List.mem_cons.mp hx with rfl|mem
    · have inTail := List.mem_append_right xs hy
      exact Item.disjoint head (tail y inTail) (dis y inTail) owned taken
    · exact others _ ⟨x,mem,owned⟩ ⟨y,hy,taken⟩

theorem distinct (h : Frame (interface V) xs rest n m) (pr : xs.Perm (us ++ ys)) :
    heap γ m ∗ (interface V).resources γ xs ⊢ ⌜Separate (interface V) us ys⌝ := by
  have live : ∀ a ∈ us ++ ys, V.valid m a.site a.held := fun a ha =>
    h.live _ (pr.mem_iff.mpr ha)
  change iprop(heap γ m ∗ V.items γ xs ⊢ _)
  iintro ⟨-,H⟩
  iapply (arrange V pr).trans (separated live) $$ H

def selected (id : String) (s : Site) (xs : List Item) :=
  s.id = id ∧ (lexical xs).names.lookup s.id = some s.loc

abbrev Focus (id : String) (a b : Item) := Edit (fun a : Item => a.site.id) id a b

theorem lookup (ok : Frame (interface V) xs rest n m) (found : selected id s xs) :
    m.lookup id = .ok (.loc s.loc) := by
  obtain ⟨rfl,bound⟩ := found
  have sc : m.scopes = lexical xs :: rest := ok.scopes
  simp [Memory.lookup,sc,bound]
  rfl

theorem valid (ok : Frame (interface V) xs rest n m) (pr : xs.Perm (a :: ys)) :
    V.valid m a.site a.held :=
  ok.live _ (pr.mem_iff.mpr (.head _))

theorem computed (ty : i.ty = .int) {x : Int} (good : Fits x) :
    Eval p (.lit i x) m (.num x) m := by
  have converted : literal i x = .num x := by
    cases i
    cases ty
    change convert .int x = _
    have z := arithmetic_int good
    simp [arithmetic] at z
    split at z <;> simp_all
  rw [← converted]
  exact Eval.lit

theorem moved (h : m.lookup id = .ok (.loc s.loc)) (ty : i.ty = Unique.ty) :
    Eval p (.cast i "NoOp" (.var l id)) m (.loc s.loc) m := by
  cases i
  cases ty
  exact Eval.cast (Eval.var h) (by decide) rfl

theorem addr (loc : m.lookup id = .ok (.loc s.loc)) (live : V.live m s) (ty : i.ty = .ptr Unique.ty) :
    Eval p (.unary i "&" false (.var l id)) m (.ptr s.loc) m := by
  cases i
  cases ty
  exact Object.addressOf (Eval.var loc) (V.address live)

theorem observe (loc : m.lookup id = .ok (.loc s.loc)) (live : V.live m s)
    (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty) :
    Eval p (.unary i "&" false (.cast l "NoOp" (.var k id))) m (.ptr s.loc) m := by
  cases i
  cases ty
  exact Object.addressOf (moved loc cast) (V.address live)

end Theseus.Applications.Owning
