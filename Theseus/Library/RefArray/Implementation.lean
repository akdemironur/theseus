import Theseus.Library.RefArray.Algorithm
import Theseus.Library.RefArray.Contract
import Theseus.Logic.IndexedLifetime

/-! One refinement proof parameterized by the element, slot
representation and method dictionary. The concrete instance uses
the typed sequence borrow. Client resources stay framed. -/
noncomputable section
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type}

structure Representation (V : View α) (d : Template) (E : Element α) : Prop where
  layout : ∀ {m s}, V.live m d s → Layout m d s
  inspect : ∀ {m s xs γ}, V.live m d s → Handles m d s E xs →
    heap γ m ∗ V.own γ s E xs ⊢ ⌜Snapshot m s E xs⌝
  swap : ∀ {m s xs x y b γ}, V.live m d s → Handles m d s E (ends x xs y) →
    Endpoints m s E b (xs.length+1) x y →
    heap γ m ∗ V.own γ s E (ends x xs y) ⊢ |==>
      (heap γ (swapped m s E b (xs.length+1) x y) ∗ V.own γ s E (ends y xs x))

def concrete : View α where
  live := Layout
  own := own
  address := Layout.address
  runtime := Layout.runtime
  preserve := Layout.preserve

theorem representation (d : Template) (E : Element α) : Representation concrete d E :=
  ⟨id,fun _ _ => own.inspect,fun _ _ edges => own.exchange edges⟩

variable {V : View α} {E : Element α} {d : Template} {p : Program} {δ : Symbols}
  {m mid : Memory} {s : Site} {xs ys : List α} {x y : α} {a : Action} {v : Value}
  {γ : GName} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

private theorem retire (h : V.live m d s) (ok : Handles m d s E ys)
    (effect : Changes m mid 0 (a.writes s))
    (update : heap γ m ∗ V.own γ s E xs ⊢ |==> (heap γ mid ∗ V.own γ s E ys))
    (run : To p (.live (.invoke i (a.name d) order :: k) stack m)
      (.live k (v :: vs) (Method.padded mid a.cost))) :
    Rule γ p (.live (.invoke i (a.name d) order :: k) stack m) m (V.own γ s E xs) k vs
      (post V γ m d s E a v ys) := by
  let out := Method.padded mid a.cost
  have changes : Changes m out a.cost (a.writes s) := by
    simpa [out,Method.padded] using effect.trans (Changes.holes mid a.cost (a.writes s))
  have broad := changes.widen (fun _ => Action.only_slots)
  have rt := changes.runtime (V.runtime h)
  refine Rule.lift (out := out) (exit := .value v) run ?_
  unfold post
  iintro H
  imod update $$ H with ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport (out := out) _ rt $$ W
    intro j b here
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp here).choose a.cost).trans here
  ipureintro
  exact ⟨rfl,rfl,changes,V.preserve h broad,ok.preserve broad.same rt⟩

theorem generic (type : d.toTypeName = E.name) (repr : Representation V d E) (ops : Operations p d) (fresh : δ.Fresh)
    (cap : 2 ≤ d.capacity ∧ d.capacity < 2^31)
    (code : p.funcs.find? (·.name == d.exchangeFn) = some (Source.exchange d δ)) :
    Spec p d V E := by
  refine ⟨type,?_⟩
  intro γ m s k vs xs a v ys step live ok phase room i order stack hd
  have h := repr.layout live
  apply Rule.inspect (repr.inspect live ok)
  intro data
  cases step with
  | size =>
    refine retire live ok (Changes.refl _ _) (by iintro H; imodintro; iexact H) ?_
    rw [ok.length]
    exact ops.size h i order stack vs k hd phase room
  | slot bound =>
    refine retire live ok (Changes.refl _ _) (by iintro H; imodintro; iexact H) ?_
    exact ops.slot h (ok.length ▸ bound) i order stack vs k hd phase room
  | atRef idx =>
    refine retire live ok (Changes.refl _ _) (by iintro H; imodintro; iexact H) ?_
    exact ops.atRef h ok data idx i order stack vs k hd phase room
  | @exchange x xs y =>
    obtain ⟨b,edges⟩ := data.endpoints
    have len := ok.length
    simp [ends] at len
    refine retire live ok.exchange edges.effect (repr.swap live ok edges) ?_
    exact algorithm ops fresh cap code h (by omega) edges hd phase room

theorem implementation (checked : Matches p d δ) (E : Element α)
    (type : d.toTypeName = E.name) : Spec p d concrete E :=
  generic type (representation d E) (operations checked) checked.shape checked.capacity checked.exchange

end Theseus.Library.RefArray
