import Theseus.Library.Ring.Dispatch

/-! An independent consumer of the abstract ring contracts.
Calls use the declaration identities and locations supplied by the importer.
No constructor state, library implementation or concrete predicate is needed. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m : Memory} {s : Site} {n g : Nat} {d : Addr} {x : Int}
  {γ : GName} {k : Code} {vs : Stack} {id source : String}

/-- Contract for a push from a separate lvalue followed by a pop.
The result of the pop is available to the caller in the continuation. -/
def Exchange (p : Program) (V : View) (n : Nat) (xs : List Int)
    (x y : Int) (ys : List Int) (cost : Nat) : Prop :=
  ∀ s m id source d g γ k vs, V.live s n m →
    m.lookup id = .ok (.loc s.loc) → m.lookup source = .ok (.loc d) →
    s.outside d → Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    ∀ loc atArg outLoc : String,
    Rule γ p (.live (.exec (.eval (push loc atArg id source)) :: .eval (pop outLoc id) :: k)
        vs m) m iprop(V.own s n γ xs ∗ integer γ d g x) k vs
      (fun e out _ => iprop(⌜e = .value (.num y) ∧ V.live s n out ∧
        out.blocks.size = m.blocks.size + cost ∧ out.scopes = m.scopes⌝ ∗
        V.own s n γ ys ∗ integer γ d g x))

theorem exchange {xs ys : List Int} {y : Int} {cost : Nat} (api : Operations p V)
    (window : Model.window n xs x = y :: ys) (budget : pushCost n xs + 12 = cost) :
    Exchange p V n xs x y ys cost := by
  intro s m id source d g γ k vs live name arg outside phase room loc atArg outLoc
  let tail := Instr.eval (pop outLoc id) :: k
  intro hist post R next
  apply To.wp (Segment.one (t := .live (.eval (push loc atArg id source) :: .drop :: tail)
    vs m) rfl rfl)
  apply append api live name arg outside (k := .drop :: tail) (fun m v => phase m v) xs
    (by omega) loc atArg hist post R
  intro e mid ev
  dsimp only [View.afterPush]
  rw [window]
  iintro ⟨H,⟨%facts,A,I⟩,R⟩
  obtain ⟨rfl,rfl,live',change⟩ := facts
  have name' : mid.lookup id = .ok (.loc s.loc) := by
    simpa only [Memory.lookup,change.scopes] using name
  have space := change.size
  have drop : To p (.live (.drop :: tail) (.unit :: vs) mid) (.live tail vs mid) := Segment.one rfl rfl
  dsimp only [resume]
  have step := remove (γ := γ) (vs := vs) (x := y) api live' name' phase (by omega) ys outLoc
    (hist ++ pushEvents m n xs) post iprop(integer γ d g x ∗ R) (fun e out events => by
      dsimp only [View.afterPop]
      iintro ⟨H,⟨%result,A⟩,I,R⟩
      obtain ⟨rfl,rfl,live'',change'⟩ := result
      rw [List.append_assoc]
      iapply next (.value (.num y)) out (pushEvents m n xs ++ Pop.events mid)
      dsimp only
      iframe
      ipureintro
      exact ⟨rfl,live'',by rw [change'.size,space,Nat.add_assoc,budget],change'.scopes.trans change.scopes⟩)
  iapply drop.wp step $$ [$H $A $I $R]

end Theseus.Library.Ring.Client
