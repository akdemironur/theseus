import Theseus.Applications.Series.Attempt
import Theseus.Applications.Series.Projection

/-! Fold a list of independent handlers. Re-establish the receiver name
and full frame for each legal answer. Record the actual outcome of every
call, including caught errors, in the public transition relation. -/
namespace Theseus.Applications.Series
open Library Mini Mini.History Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : Mini.View} {pv : PlanView} {borrow : Append.SourceView}
  {s : Site} {m out : Memory} {q u : Mini.State} {b c : Budget} {γ : GName} {lines : List Line}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion}

def script (id : String) (lines : List Line) := lines.map (Line.call id)

theorem ordinary (id : String) (lines : List Line) (base : Object.Ordinary k) :
    Object.Ordinary (code (script id lines) k) := by
  induction lines with
  | nil => exact base
  | cons _ _ ih => exact fun m v => ih m v

theorem idle (id : String) (lines : List Line) (base : History.Free m k) :
    History.Free m (code (script id lines) k) := by
  induction lines with
  | nil => exact base
  | cons _ _ ih => exact fun j lt => ih j lt

theorem runLines (spec : History.Spec p v pv borrow)
    (valid : ∀ l ∈ lines, l.valid) (ordinaryK : Object.Ordinary k)
    (ready : Ready v pv s m q b) (name : m.lookup s.id = .ok (.loc s.loc))
    (free : History.Free m k) (room : m.blocks.size + slots q.size lines.length ≤ 2^31) :
    Rule γ p (.live (code (script s.id lines) k) vs m) m (usingPlan v pv γ s q b)
      k vs (History.result v pv γ s m q b (lines.map Line.op)) := by
  induction lines generalizing m q b with
  | nil =>
    intro w Φ R next
    have done := next .fall m []
    simp only [resume,List.append_nil,History.result] at done
    rw [show code (script s.id []) k = k from rfl]
    iintro ⟨H,V,F⟩
    iapply done
    iframe H F
    iexists q
    iexists b
    iexists ([] : List History.Record)
    iframe
    ipureintro
    exact ⟨trivial,rfl,ready,.nil _ _ _⟩
  | cons first rest ih =>
    intro w Φ R next
    have hd := slots_head q.size rest.length
    rw [List.length_cons] at room
    refine operate spec ready name (valid first List.mem_cons_self)
      (ordinary s.id rest ordinaryK) (idle _ _ free) (by omega) ?_
    intro mid state credits response d step effect le active
    have spend := slots_cons (count := rest.length) step.bound le
    have size := effect.added.size
    have now : mid.lookup s.id = .ok (.loc s.loc) := by
      simpa only [Memory.lookup,effect.added.scopes] using name
    refine ih (fun l h => valid l (List.mem_cons_of_mem first h)) active now
      (fun j ge => free j (by omega)) (by omega) (w ++ response.events) Φ R ?_
    intro exit last word
    unfold History.result
    iintro ⟨H,⟨%u,%z,%rs,%facts,V⟩,F⟩
    obtain ⟨rfl,rfl,final,trace⟩ := facts
    have proceed := next .fall last (events (response :: rs))
    simp only [resume,History.result,events,List.flatMap_cons,List.append_assoc] at proceed ⊢
    iapply proceed
    iframe H F
    iexists u
    iexists z
    iexists (response :: rs)
    iframe
    ipureintro
    exact ⟨trivial,rfl,final,.cons step effect le trace⟩

theorem observe {d : Int} {rs : List History.Record}
    (facts : Trace s m q (Caller.unlimited d) (lines.map Line.op) out u c rs) :
    u.cap = lines.foldl update q.cap ∧ u.size = lines.foldl surviving q.size ∧ u.size ≤ q.size := by
  induction lines generalizing m q d rs with
  | nil => cases facts; exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons first rest ih =>
    cases facts with
    | cons step _ _ trace =>
      obtain ⟨n,cap,z,rfl⟩ := project first step
      obtain ⟨result,current,le⟩ := ih trace
      rw [List.foldl_cons,List.foldl_cons,← cap,← n]
      refine ⟨result,current,Nat.le_trans le ?_⟩
      rw [n]
      unfold surviving
      split <;> omega

end Theseus.Applications.Series
