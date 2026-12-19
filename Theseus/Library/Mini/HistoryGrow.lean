import Theseus.Library.Mini.HistoryPost

/-! Refine the two public growth paths to the same state machine.
The bound includes a failed final construction, reverse cleanup and
the enclosing method's private blocks. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {v : View} {pv : PlanView} {γ : GName} {m : Memory} {s : Site}
  {q : State} {b : Budget} {a : Op} {n : Nat} {x : Item} {last : Option Item}

private theorem refused_bound {d code c} (stop : Copy.Refused b d code c) : d ≤ 7 := by
  cases stop <;> decide

theorem copied (mode : Copying q a n last) :
    Refines (Grow.post v pv γ m s q b n last 2) (post v pv γ m s q b a) := by
  have max := Grow.count_max q last
  have temp : (⟨"d19",(Method.padded m 2).blocks.size+3⟩ : Site) = copyTemp m.blocks.size := by
    simp only [Method.padded,Object.holes_size,copyTemp]
  intro e out w
  unfold Grow.post
  split
  · rename_i zero
    dsimp only [Grow.refusedTable]
    iintro ⟨%facts,V,E⟩
    obtain ⟨rfl,rfl,back,live,plan⟩ := facts
    iapply error_post (.table mode zero) back (by omega) live plan $$ [$V $E]
  rename_i charged
  split
  · dsimp only [Grow.completed,Grow.completedEvents]
    iintro ⟨%u,%paid,%facts,V⟩
    obtain ⟨rfl,rfl,_,passed,len,values,cap,step,live,plan⟩ := facts
    rw [temp]
    iapply value_post (.copied mode charged passed len values cap) (.replaced step)
      (by omega) live plan $$ V
  · dsimp only [Grow.refusedCopy,Grow.events]
    iintro ⟨%r,%facts,V,E⟩
    obtain ⟨rfl,rfl,unique,lt,contents,passed,stop,back,_,live,plan⟩ := facts
    rw [temp] at unique ⊢
    have cost := refused_bound stop
    simp only [Grow.Refusal.budget] at *
    iapply error_post (.copyFail mode charged unique lt contents passed stop) back (by omega) live plan $$ [$V $E]

theorem reserve {k : Int} :
    Refines (Reserve.post v pv γ m s q b k) (post v pv γ m s q b (.reserve false k)) := by
  unfold Reserve.post
  split
  · exact early (.excessive (by assumption)) (by omega)
  split
  · exact copied (.reserve (by assumption) (by omega))
  · exact unchanged (by omega)

theorem move {k : Int} :
    Refines (Relocate.post v pv γ m s q b k) (post v pv γ m s q b (.reserve true k)) := by
  unfold Relocate.post
  split
  · exact early (.excessive (by assumption)) (by omega)
  rename_i le
  split
  · exact unchanged (by assumption)
  rename_i grow
  split
  · exact early (.moveTable (by omega) (by omega) (by assumption)) (by omega)
  rename_i charge
  split
  · rename_i ok
    intro e out w
    dsimp only [Relocate.completed]
    iintro ⟨%u,%facts,V⟩
    obtain ⟨rfl,rfl,_,len,values,cap,step,live,plan⟩ := facts
    have model := Step.moved (base := m.blocks.size) (n := k) (by omega) (by omega) ok len values cap
    simp only [Relocate.tempSite,moveTemp] at *
    iapply value_post model (.replaced step) (by omega) live plan $$ V
  · rename_i failed
    intro e out w
    dsimp only [Relocate.failed]
    iintro ⟨%u,%facts,V,E⟩
    obtain ⟨rfl,rfl,_,len,lt,contents,step,_,live,plan⟩ := facts
    have model := Step.moveFail (base := m.blocks.size) (n := k)
      (by omega) (by omega) charge failed len (by omega) (by rw [len]; exact contents)
    rw [len] at model
    simp only [Relocate.tempSite,moveTemp] at *
    iapply error_post model step (by omega) live plan $$ [$V $E]

theorem push (legal : q.Legal) :
    Refines (Push.post v pv γ m s q x b) (post v pv γ m s q b (.push x)) := by
  unfold Push.post
  split
  · rename_i space
    unfold Push.inCapacity
    split
    · exact early (.fastFail space (.allocation (by assumption))) (by omega)
    rename_i charge
    split
    · exact early (.fastFail space (.copy charge (by assumption))) (by omega)
    rename_i copy
    intro e out w
    dsimp only [Push.appended,Push.newItem]
    iintro ⟨%facts,V⟩
    obtain ⟨rfl,rfl,step,live,plan⟩ := facts
    have model := Step.fast (base := m.blocks.size) (x := x) space charge copy
    iapply value_post model (.snoc step (by simp)) (by omega) live plan $$ V
  rename_i full
  split
  · exact early (.full (by assumption)) (by omega)
  have := legal.limit
  have := legal.space
  exact copied (.push (by omega) (by omega))

end Theseus.Library.Mini.History
