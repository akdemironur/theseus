import Theseus.Library.RefArray.ClientPair

/-! Caller-local lifetime rules are independent of the container's
body. A prelude must construct the two named objects and also provide
an epilogue that reclaims them after any permitted slot update. -/
noncomputable section
namespace Theseus.Library.RefArray.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type}

def Prepared (p : Program) (d : Template) (g : File) (E : Element α)
    (pre : List Stmt) (a b : Int) : Prop :=
  ∃ f x y, E.value x = a ∧ E.value y = b ∧ Pair f E g x y ∧
    (∀ k, To p (.live (pre.map Instr.exec ++ k) [] ({} : Memory).enter)
      (.live k [] f.data.before)) ∧
    ∀ answer, Exit p f d g.tail.cost answer

def Entry (p : Program) (d : Template) (g : File) (E : Element α) (mid : List Bool)
    (pre : List Stmt) : Prop :=
  initial p = .live [.exec (.block (pre ++ g.script d (g.ids mid) E.via)),
    .endCall "main" .int] [] {}

variable {p : Program} {d : Template} {g : File} {E : Element α} {V : View α}
  {mid : List Bool} {choice : Bool} {pre : List Stmt} {a b : Int}

theorem complete (entry : Entry p d g E mid pre) (req : Request d g mid choice)
    (prep : Prepared p d g E pre a b) (spec : Spec p d V E) (setup : Setup p d V E) :
    Complete p (pick a b choice) := by
  obtain ⟨f,x,y,rfl,rfl,pair,start,done⟩ := prep
  have value : pick (E.value x) (E.value y) choice = E.value (pick x y choice) := by
    cases choice <;> rfl
  rw [value]
  intro γ Φ last
  rw [entry]
  apply To.wp Arguments.block
  rw [List.map_append,List.append_assoc]
  apply (start (g.code d mid E.via)).wp
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) ?_ pair.runtime) ?_
  · intro j c present
    cases j <;> simp at present
  exact pair.run spec setup req (done _) last

end Theseus.Library.RefArray.Caller
