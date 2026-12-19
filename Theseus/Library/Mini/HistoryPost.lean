import Theseus.Library.Mini.HistoryAPI

/-! Normalize the public method postconditions before returning past
the statement's scope or entering its integer handler. -/
noncomputable section
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

inductive Signal
  | value (v : Value)
  | raised (j : Nat) (code : Int)

def Signal.exit : Signal → Exit
  | .value v => .value v
  | .raised j _ => .raised (Catch.object j)

def Signal.reply : Signal → Reply
  | .value v => .returned v
  | .raised _ x => .caught x

def Signal.rights (γ : GName) : Signal → Assertion
  | .value _ => iprop(emp)
  | .raised j code => Catch.rights γ j code

def Signal.footprint (m out : Memory) (s : Site) (q u : State) : Signal → Prop
  | .value _ => ∃ d, Effect m out s q u d ∧ d ≤ 9*q.size+26
  | .raised j code => ∃ d, Grow.RolledBack m out q.plan d j code ∧ d ≤ 9*q.size+26 ∧ u = q

def post (v : View) (pv : PlanView) (γ : GName) (m : Memory) (s : Site)
    (q : State) (b : Budget) (a : Op) : Ensures := fun e out w =>
  iprop(∃ u : State, ∃ c : Budget, ∃ sig : Signal,
    ⌜e = sig.exit ∧ Step m.blocks.size a q b u c ⟨sig.reply,w⟩ ∧ sig.footprint m out s q u ∧
      v.live s u out ∧ pv.live u.plan out⌝ ∗
    usingPlan v pv γ s u c ∗ sig.rights γ)

variable {v : View} {pv : PlanView} {γ : GName} {m out : Memory} {s : Site}
  {q u : State} {b c : Budget} {a : Op} {w : Word} {d j : Nat} {x : Int} {value : Value}

theorem value_post (step : Step m.blocks.size a q b u c ⟨.returned value,w⟩)
    (effect : Effect m out s q u d) (bound : d ≤ 9*q.size+26)
    (live : v.live s u out) (plan : pv.live u.plan out) :
    usingPlan v pv γ s u c ⊢ post v pv γ m s q b a (.value value) out w := by
  unfold post
  iintro V
  iexists u
  iexists c
  iexists Signal.value value
  simp only [Signal.rights]
  iframe
  ipureintro
  exact ⟨rfl,step,⟨d,effect,bound⟩,live,plan⟩

theorem error_post (step : Step m.blocks.size a q b q c (fail x w))
    (effect : Grow.RolledBack m out q.plan d j x) (bound : d ≤ 9*q.size+26)
    (live : v.live s q out) (plan : pv.live q.plan out) :
    usingPlan v pv γ s q c ∗ Catch.rights γ j x ⊢
      post v pv γ m s q b a (.raised (Catch.object j)) out w := by
  unfold post
  iintro ⟨V,E⟩
  iexists q
  iexists c
  iexists Signal.raised j x
  simp only [Signal.rights]
  iframe
  ipureintro
  exact ⟨rfl,step,⟨d,effect,bound,rfl⟩,live,plan⟩

def Refines (A B : Ensures) := ∀ e out w, iprop(A e out w ⊢ B e out w)

theorem early (step : Step m.blocks.size a q b q c (fail x [])) (bound : d+1 ≤ 9*q.size+26) :
    Refines (rejected v pv γ m s q c d x) (post v pv γ m s q b a) := by
  intro e out w
  dsimp only [rejected]
  iintro ⟨%facts,V,E⟩
  obtain ⟨rfl,rfl,back,live,plan⟩ := facts
  iapply error_post step back bound live plan $$ [$V $E]

theorem unchanged {n : Int} {move : Bool} (small : n ≤ q.cap) :
    Refines (Reserve.unchanged v pv γ m s q b) (post v pv γ m s q b (.reserve move n)) := by
  intro e out w
  unfold Reserve.unchanged
  iintro ⟨%facts,V⟩
  obtain ⟨rfl,rfl,rfl,live,plan⟩ := facts
  have effect : Effect m (Method.padded m 2) s q q 2 := .read (Changes.holes m 2 _)
  iapply value_post (.small (move := move) small) effect (by omega) live plan $$ V

end Theseus.Library.Mini.History
