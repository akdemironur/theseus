import Theseus.Library.Queue.Contract

/-! Frame a second queue borrowing from the same allocation. Distinct
element ranges are enforced by ownership. Only the two object footprints
need a separate layout hypothesis. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Apart (s t : Site) := ∀ j, s.ownsBlock j → ¬ t.ownsBlock j

variable {V : View} {s t : Site} {n N g G : Nat} {m out : Memory}
  {xs ys : List Int} {a : Addr} {p : Program} {x old : Int}
  {self arg : Expr} {k : Code} {vs : Stack} {γ : GName} {w : Word} {Φ : Post} {i : Info}

theorem Apart.symm (h : Apart s t) : Apart t s := fun j ht hs => h j hs ht

theorem View.afterPush (live : V.live t N m) (apart : Apart s t)
    (same : s.base.block = t.base.block) (step : Changes m out 2 (pushWrites s n xs)) :
    V.live t N out := by
  apply V.frame live step
  rintro j ht ⟨_,hs|rfl⟩
  · exact apart j hs ht
  · have := V.borrowed live
    unfold Site.ownsBlock at ht
    omega

theorem View.afterPop (live : V.live t N m) (apart : Apart s t)
    (outside : t.outside a) (step : Changes m out 1 (popWrites s a xs)) :
    V.live t N out := by
  apply V.frame live step
  rintro j ht ⟨_,hs|rfl⟩
  · exact apart j hs ht
  · unfold Site.outside at outside
    unfold Site.ownsBlock at ht
    omega

theorem Spec.push_frame (spec : Spec p V) (live : V.live s n m) (other : V.live t N m)
    (apart : Apart s t) (same : s.base.block = t.base.block)
    (receiver : Eval p self m (.ptr s.loc) m) (argument : Eval p arg m (.num x) m)
    (fits : Fits x) (ok : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ out, V.live s n out → V.live t N out → Changes m out 2 (pushWrites s n xs) →
      heap γ out ∗ V.own s g n γ (pushes n xs x) ∗ V.own t G N γ ys ⊢
        wp p (.live k (boolean (decide (xs.length < n)) :: vs) out) w Φ) :
    heap γ m ∗ V.own s g n γ xs ∗ V.own t G N γ ys ⊢
      wp p (.live (.eval (.call i pushName [self,arg]) :: k) vs m) w Φ := by
  have rule := (spec.push s g n xs x fits).unary (i := i) (γ := γ) (vs := vs)
    receiver argument ok live room
  iintro ⟨W,H,F⟩
  iapply rule.use (R := V.own t G N γ ys) (fun out l step => by
    dsimp only [View.obj]
    iintro ⟨W,H,-,F⟩
    iapply next out l (View.afterPush other apart same step) step $$ [$W $H $F])
  dsimp only [View.obj,unitR]
  iframe

theorem Spec.pop_frame {h : Nat} (spec : Spec p V) (live : V.live s n m) (other : V.live t N m)
    (apart : Apart s t) (first : s.outside a) (second : t.outside a)
    (receiver : Eval p self m (.ptr s.loc) m) (argument : Eval p arg m (.loc a) m)
    (ok : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out, V.live s n out → V.live t N out → Changes m out 1 (popWrites s a xs) →
      heap γ out ∗ V.own s g n γ xs.tail ∗ output a h (popped xs old) γ ∗ V.own t G N γ ys ⊢
        wp p (.live k (boolean (!xs.isEmpty) :: vs) out) w Φ) :
    heap γ m ∗ V.own s g n γ xs ∗ output a h old γ ∗ V.own t G N γ ys ⊢
      wp p (.live (.eval (.call i popName [self,arg]) :: k) vs m) w Φ :=
  ((spec.pop s g n xs a h old first).unary receiver argument ok live room).use
    (fun out l step => next out l (View.afterPop other apart second step) step)

end Theseus.Library.Queue
