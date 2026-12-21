import CombinedBindings
import CombinedOpen

/-! Two installations of one client proof. Both require concrete
    realizations of the method and lifetime contracts before their
    return and footprint guarantees can be used. -/
namespace Combined.Native
open Theseus Theseus.Logic Theseus.Framework

variable {p h : Program} {i j : Nat} {d : Source p}

theorem Checked.initialState (check : Checked h d i j) : Entry p d.a d.b d.ctor := by
  have found := d.entry.found
  rw [check.key] at found
  unfold Entry initial
  rw [found,check.link.noModule]
  simp only [check.body]
  rfl

def Checked.root (check : Checked h d i j) (label : Lean.Name) :
    Occurrence.At p ⟨label,[]⟩ "main" ⟨[],.int,false,false⟩ 19 (.stmt (main d.a d.b d.ctor)) :=
  ⟨d.entry,check.key,check.position,check.entry,by rw [check.body]; rfl⟩

def abRoot := abChecked.root ``Pair.clientAB
def baRoot := baChecked.root ``Pair.clientBA

theorem Checked.calls (check : Checked h d i j) :
    let root := Occurrence.Node.stmt d.entry.fn.body
    root.atPath [1,0,0] = some (.expr (test.call d.a total.id)) ∧
    root.atPath [2,2,0,0] = some (.expr (move.send d.b "d38" "d39")) ∧
    root.atPath [3,0] = some (.expr (Accumulator.Client.getCall d.a total.id total.getLoc)) := by
  rw [check.body]
  exact ⟨rfl,rfl,rfl⟩

theorem sameCaller :
    ab.entry.fn = ba.entry.fn ∧ ab.a = ba.a ∧ ab.b = ba.b ∧ ab.ctor = ba.ctor ∧
    ¬ Header.Linked Pair.ab Pair.clientBA ∧ ¬ Header.Linked Pair.ba Pair.clientAB := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro swapped
    have names : some "Accumulator" = some "OwnerCell" :=
      congrArg (fun rs => rs.head?.map Record.name) swapped.records
    contradiction
  · intro swapped
    have names : some "OwnerCell" = some "Accumulator" :=
      congrArg (fun rs => rs.head?.map Record.name) swapped.records
    contradiction

def ClientAt (d : Source p) :=
  ∀ {S : Type} {V : Accumulator.View S} {W : Owner.View},
    Accumulator.Spec p d.a.advance d.a.get V →
    ∀ life : Accumulator.Client.Lifetime p d.a V total 4,
    Stable V → life.installed.blocks[0]? = some none → life.installed.constantFloor = none →
    Owner.Client.Ops p d.b W → Owner.Client.Active W → Owner.Destroy p d.b.destroy W →
    Declare p d.b d.ctor W → Owner.Client.Complete p 7 19 (history d.b)

theorem clientAB : ClientAt ab :=
  fun ops life stable zero runtime owner active destroy declare =>
    verify abChecked.initialState ops life stable zero runtime owner active destroy declare

theorem clientBA : ClientAt ba :=
  fun ops life stable zero runtime owner active destroy declare =>
    verify baChecked.initialState ops life stable zero runtime owner active destroy declare

#print axioms abRoot
#print axioms baRoot
#print axioms Checked.calls
#print axioms sameCaller
#print axioms clientAB
#print axioms clientBA

end Combined.Native
