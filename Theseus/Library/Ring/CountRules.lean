import Theseus.Logic.Observer
import Theseus.Library.Ring.Observers

/-! A small spatial view of the two count fields. Other tickets, in
particular the entire backing slice and the popper, are framed. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Counts where
  loc : Addr
  used : Addr
  limit : Addr
  usedGen : Nat
  limitGen : Nat

namespace Counts

def binding (b : Block) (name : String) (a : Addr) : Prop :=
  ∃ f, b.fields.find? (·.id == name) = some f ∧ f.binding = some a

structure Layout (s : Counts) (m : Memory) (b : Block) : Prop where
  receiver : Receiver m s.loc b ringName
  self : b.arraySite = none
  used : binding b sizeId s.used
  limit : binding b capacityId s.limit

def live (s : Counts) (m : Memory) : Prop := ∃ b, s.Layout m b

def own (s : Counts) (γ : GName) (x : Nat × Nat) := iprop(
  cell γ s.used s.usedGen .ulong .live (.num x.1) ∗
  cell γ s.limit s.limitGen .ulong .live (.num x.2))

variable {s : Counts} {m out : Memory} {n cap : Nat} {p : Program}
  {γ : GName} {b : Block} {d : Nat}

theorem runtime (h : s.live m) : m.constantFloor = none := by
  obtain ⟨_,l⟩ := h
  exact l.receiver.runtime

theorem preserve (h : s.live m) (step : Changes m out d (fun _ => False)) : s.live out := by
  obtain ⟨b,l⟩ := h
  have r := l.receiver
  exact ⟨b,⟨{r with
    present := (step.same _ (Array.getElem?_eq_some_iff.mp r.present).choose id).trans r.present
    runtime := step.runtime r.runtime},l.self,l.used,l.limit⟩⟩

theorem address (h : s.live m) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  obtain ⟨b,l⟩ := h
  simp [Memory.address,l.receiver.element,l.self,Bind.bind,Except.bind,Pure.pure,Except.pure]

def view (s : Counts) : Indexed.View (Nat × Nat) :=
  ⟨s.loc,s.live,s.own,address⟩

def ready (s : Counts) (m : Memory) (n cap : Nat) : Prop :=
  ∃ b, Receiver m s.loc b ringName ∧ Ring.Word m b sizeId n ∧ Ring.Word m b capacityId cap

theorem read {X : GName → Assertion} (h : s.live m) :
    heap γ m ∗ s.own γ (n,cap) ∗ X γ ⊢ ⌜s.ready m n cap⌝ := by
  obtain ⟨b,l⟩ := h
  obtain ⟨f,hf,fd⟩ := l.used
  obtain ⟨g,hg,gd⟩ := l.limit
  unfold own
  iintro ⟨W,⟨N,C⟩,-⟩
  ihave %used := Indexed.agreement $$ [$W $N]
  ihave %limit := Indexed.agreement $$ [$W $C]
  obtain ⟨c,hc⟩ := used
  obtain ⟨d,hd⟩ := limit
  ipureintro
  exact ⟨b,l.receiver,⟨f,s.used,c,s.usedGen,hf,fd,hc⟩,⟨g,s.limit,d,s.limitGen,hg,gd,hd⟩⟩

def Observer (p : Program) (s : Counts) (n cap : Nat) (name : String) (answer : Value) : Prop :=
  ∀ X, Indexed.Method p name s.view [] (n,cap) (n,cap) answer 1 (fun _ => False) X X

private theorem lift {name : String} {v : Value}
    (spec : ∀ {m b}, Receiver m s.loc b ringName → Ring.Word m b sizeId n →
      Ring.Word m b capacityId cap → Observation p m s.loc name v) :
    Observer p s n cap name v := by
  intro X
  refine Indexed.Method.observer (ready := fun m => s.ready m n cap) X runtime preserve
    (read (X := X)) ?_
  rintro m i order stack vs k _ ⟨b,receiver,count,limit⟩ hd phase space
  exact spec receiver count limit i order stack vs k hd phase space

variable (link : Header.Linked library p)
include link

theorem size_spec : Observer p s n cap sizeName (.num n) :=
  lift fun h count _ => size link h count

theorem capacity_spec : Observer p s n cap capacityName (.num cap) :=
  lift fun h _ limit => capacity link h limit

theorem empty_spec : Observer p s n cap emptyName (boolean ((n : Int) == 0)) :=
  lift fun h count _ => empty link h count

theorem full_spec : Observer p s n cap fullName (boolean ((n : Int) == (cap : Int))) :=
  lift fun h count limit => full link h count limit

end Counts
end Theseus.Library.Ring
