import TemplateFacts

/-! Split numeric inference before searching. Each component has its own
candidate list and universal checker. The loop still takes the original
Templates.Facts, with the exact fee and the original distance measure. -/
namespace Theseus.Tests.Remove
open Framework Framework.Propagation PropagationCases

def Cap (p : Profile) (v : Point) := v.x ≤ v.size + (p.pace - 1)
def Fields (p : Profile) (v : Point) := v.x = p.pace*v.tick ∧ v.paid = p.fee*v.tick

def Initial (P : Point → Prop) := ∀ n, P (start n)
def Preserve (p : Profile) (P : Point → Prop) :=
  ∀ v, P v → allowed p v .back → P (move p v)
def Descent (p : Profile) :=
  ∀ v, allowed p v .back → rank (move p v) < rank v

structure Part (p : Profile) (obligation : Point → Prop) where
  actual : Point → Prop
  initial : Initial actual
  maintain : Preserve p actual
  project : ∀ v, actual v → obligation v

def assemble (l : Loop) (cap : Part (profile l) (Cap (profile l)))
    (fields : Part (profile l) (Fields (profile l))) (drop : Descent (profile l)) :
    Templates.Facts l where
  valid v := cap.actual v ∧ fields.actual v
  init n := ⟨cap.initial n, fields.initial n⟩
  read {v} h := ⟨cap.project v h.1, (fields.project v h.2).1, (fields.project v h.2).2⟩
  step {v} h go :=
    ⟨⟨cap.maintain v h.1 go, fields.maintain v h.2 go⟩, drop v go⟩

/- Keep all relative upper bounds accepted by branch propagation. The
application considers only back edges here, even on effectful search. -/
def caps (p : Profile) := (List.range 5).filter fun c => preserved p (.cap c)
def rates (p : Profile) := (List.range 5).filter fun a => preserved p (.stride a)
def fees (p : Profile) := (List.range 5).filter fun b => preserved p (.slots b)

def inferCap (l : Loop) : Part (profile l) (Cap (profile l)) where
  actual v := ∀ c ∈ caps (profile l), v.x ≤ v.size + c
  initial n c _ := Nat.zero_le _
  maintain v _ go c hc := by
    have pace : (profile l).pace ≤ c+1 := of_decide_eq_true (List.mem_filter.mp hc).2
    change v.x < v.size at go
    change v.x + (profile l).pace ≤ v.size + c
    omega
  project _ h := h _ (by cases l <;> decide)

theorem exactFields (p : Profile) (v : Point) (a b : Nat) (ha : a ∈ rates p) (hb : b ∈ fees p) :
    v.x = a*v.tick ∧ v.paid = b*v.tick ↔ Fields p v := by
  have x : a = p.pace := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have y : b = p.fee := beq_iff_eq.mp (List.mem_filter.mp hb).2
  rw [x,y]; rfl

def inferFields (l : Loop) : Part (profile l) (Fields (profile l)) where
  actual v := ∀ a ∈ rates (profile l), ∀ b ∈ fees (profile l),
    v.x = a*v.tick ∧ v.paid = b*v.tick
  initial n _ _ _ _ := by simp [start]
  maintain v h _ a ha b hb := by
    obtain ⟨hx,hy⟩ := (exactFields _ _ _ _ ha hb).mp (h a ha b hb)
    apply (exactFields _ _ _ _ ha hb).mpr
    simp [Fields,move,hx,hy,Nat.mul_add]
  project _ h := h _ (by cases l <;> decide) _ (by cases l <;> decide)

/- A numeric projection of the existing rank vocabulary. Only a failed
sample is decisive. A proposed distance needs a proof for every back edge. -/
def project (v : Point) : Invariant.View Nat :=
  Invariant.scalar v.size v.tick ⟨v.x,v.paid⟩

def choose (p : Profile) :=
  let probe := Invariant.Event.move (project (start 1)) (project (move p (start 1)))
  ([.fixed,.value .x,.value .y,.elapsed,.distance] : List Invariant.Rank).find?
    fun r => !probe.stuck r

theorem checkedDrop (p : Profile) (chosen : choose p = some .distance) : Descent p := by
  have ok := List.find?_some chosen
  simp [Invariant.Event.stuck,Invariant.Rank.eval,project,Invariant.scalar,
    Recurrence.intervalRank,start,move] at ok
  intro v go
  change v.x < v.size at go
  simp only [rank,move]
  omega

theorem inferDrop (l : Loop) : Descent (profile l) :=
  checkedDrop _ (by cases l <;> rfl)

/-- The manual path fixes the predicate before proving its two laws. -/
def explicitPart {p : Profile} {P : Point → Prop}
    (base : Initial P) (step : Preserve p P) : Part p P :=
  ⟨P,base,step,fun _ h => h⟩

theorem capStart (l : Loop) : Initial (Cap (profile l)) := fun _ => Nat.zero_le _

theorem capNext (l : Loop) : Preserve (profile l) (Cap (profile l)) := by
  intro v _ go
  change v.x < v.size at go
  simp only [Cap,move]
  omega

theorem fieldsStart (l : Loop) : Initial (Fields (profile l)) := by
  intro n
  simp [Fields,start]

theorem fieldsNext (l : Loop) : Preserve (profile l) (Fields (profile l)) := by
  rintro v ⟨x,paid⟩ _
  simp [Fields,move,x,paid,Nat.mul_add]

theorem manualDrop (l : Loop) : Descent (profile l) := by
  intro v go
  change v.x < v.size at go
  have pace := Templates.positive l
  simp only [rank,move]
  omega

#print axioms inferCap
#print axioms inferFields
#print axioms inferDrop
#print axioms manualDrop
#print axioms capStart
#print axioms capNext
#print axioms fieldsStart
#print axioms fieldsNext

end Theseus.Tests.Remove
