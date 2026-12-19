import Theseus.Library.Mini.HistoryGrow

/-! A single symbolic operation, including arbitrary order of receiver
and stable argument evaluation. Only public method specifications are
used to obtain its result. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m : Memory} {s : Site} {q u : State} {b : Budget} {a : Op}
  {k : Code} {vs : Stack} {e : Expr} {d : Nat} {value : Value} {xs : List Item}

def Run (γ : GName) (p : Program) (v : View) (pv : PlanView) (m : Memory) (s : Site)
    (q : State) (b : Budget) (a : Op) (e : Expr) (k : Code) (vs : Stack) :=
  Rule γ p (.live (.eval e :: k) vs m) m (usingPlan v pv γ s q b)
    k vs (post v pv γ m s q b a)

theorem observer (ready : Ready v pv s m q b) (step : Step m.blocks.size a q b q b (read value))
    (bound : d ≤ 9*q.size+26) (run : Read γ p v s q m e value d k vs) :
    Run γ p v pv m s q b a e k vs := by
  intro w Φ R next
  unfold usingPlan
  iintro ⟨H,⟨V,P⟩,F⟩
  iapply run w Φ iprop(pv.own γ q.plan b ∗ R) (fun exit out word => by
    iintro ⟨H,⟨%facts,V⟩,P,F⟩
    obtain ⟨rfl,rfl,live,change⟩ := facts
    have plan := pv.extend ready.plan (fun j lt _ => change.same j lt id) (v.runtime live)
    iapply next (.value value) out []
    iframe H F
    iapply value_post step (.read change) bound live plan
    unfold usingPlan
    iframe) $$ [$H $V $P $F]

theorem shrink (step : Step m.blocks.size a q b u (counted b xs) (ok (releases xs)))
    (bound : d ≤ 9*q.size+26)
    (plan : u.plan = q.plan)
    (subset : ∀ j, u.dynamic j → q.dynamic j)
    (gone : ∀ j, q.dynamic j → ¬u.dynamic j → inside xs j) :
    Refines (removed v pv γ m s q u b xs d) (post v pv γ m s q b a) := by
  intro exit out word
  unfold removed
  iintro ⟨%facts,V⟩
  obtain ⟨rfl,rfl,_,change,_,live,paid⟩ := facts
  iapply value_post step (.shrink change plan subset gone) bound live paid $$ V

theorem call (spec : Spec p v pv borrow) (ready : Ready v pv s m q b)
    (arg : Operand p borrow s m q e a) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    Run γ p v pv m s q b a e k vs := by
  obtain ⟨live,plan,legal,guarded⟩ := ready
  cases arg with
  | size receiver =>
    exact observer ⟨live,plan,legal,guarded⟩ .size (by omega)
      (spec.observe.readSize live receiver ordinary (by omega))
  | capacity receiver =>
    exact observer ⟨live,plan,legal,guarded⟩ .capacity (by omega)
      (spec.observe.readCapacity live receiver ordinary (by omega))
  | access receiver index view =>
    exact observer ⟨live,plan,legal,guarded⟩ (.access view) (by omega)
      (spec.observe.readAt live receiver ordinary view index (by omega))
  | reserve receiver value fit =>
    exact ((spec.reserve live plan legal guarded fit ordinary safe room).unary receiver value).consequence
      .rfl reserve
  | move receiver value fit =>
    exact ((spec.move live plan legal guarded fit ordinary safe room).unary receiver value).consequence
      .rfl move
  | push receiver value src =>
    exact ((spec.push live plan legal guarded src ordinary safe room).unary receiver value).consequence
      .rfl (push (v.legal live))
  | clear receiver =>
    refine (Remove.apply spec.drop.clear live plan legal ordinary (by omega) receiver).consequence .rfl
      (shrink .clear (by omega) rfl ?_ ?_)
    · rintro j (same|⟨_,bad,_⟩)
      · exact .inl same
      · cases bad
    · rintro j (table|item) no
      · exact (no (.inl table)).elim
      · exact item
  | @pop u _ _ x receiver =>
    refine (Remove.apply spec.drop.pop live plan legal ordinary (by omega) receiver).consequence .rfl
      (shrink .pop (by omega) rfl ?_ ?_)
    · rintro j (table|inside)
      · exact .inl table
      · exact .inr (State.inside_push.mpr (.inl inside))
    · rintro j (table|item) no
      · exact (no (.inl table)).elim
      · exact ⟨x,.head _,(State.inside_push.mp item).resolve_left (fun hit => no (.inr hit))⟩

end Theseus.Library.Mini.History
