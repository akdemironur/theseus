import Theseus.Library.Concurrent.CellLink
import Theseus.Library.Concurrent.Adequacy

/-! Progress, race freedom and commit order for arbitrary finite paths
of the imported cell client. No bounded scheduler appears in the proof. -/
namespace Theseus.Library.Concurrent.Cell

def commit : Event Unit Int → Option Int
  | .commit _ _ z => some z
  | _ => none

def future : Nat → Int → List Int
  | 0, _ => []
  | k+1, x => next x :: future k (next x)

variable {n x : Int} {loc : Guard.Loc} {ws : Workers Unit Int}
    {h : Log Unit Int} {es : List Race.Event} {m : Machine Unit Int}
    {s : Pool Unit Int} {u : State}

theorem commits (tr : Trace (source loc n) (model n) ws h x) :
    h.filterMap commit ++ future (remaining ws) x = [next n,next (next n)] := by
  induction tr with
  | empty => rfl
  | call _ idle todo ih =>
    simpa [List.filterMap_append,List.filterMap_cons,commit,remaining_call idle todo] using ih
  | @commit ws h x t op a z y _ wait result ih =>
    have changed : y = next x := (congrArg Prod.snd result).symm
    have seen : a = next x := (congrArg (fun v => v.1.1) result).symm
    rw [remaining_wait wait a z,future] at ih
    rw [changed,List.filterMap_append]
    simpa [commit,seen] using ih
  | ret _ replied ih =>
    simpa [List.filterMap_append,List.filterMap_cons,commit,remaining_ret replied] using ih

theorem safety (path : Path program config (.boot (initial program)) m) :
    Safe program config (model 0) (post 0) m ∧ ¬Race.DataRace m.events :=
  verified.adequacy path

theorem progress (path : Path program config (.boot (initial program)) (.running s)) :
    Enabled program config s ∧ s.log.filterMap commit <+: [1,2] := by
  obtain ⟨⟨x,tr,_⟩,enabled,_⟩ := verified.prefix path
  exact ⟨enabled,_,commits tr⟩

theorem afterJoins (path : Path program config (.boot (initial program)) (.finish h es u)) :
    h.filterMap commit = [1,2] := by
  obtain ⟨ws,x,tr,done⟩ := verified.joined path
  have all := commits tr
  rw [finished done,future,List.append_nil] at all
  exact all

theorem only {o : Outcome}
    (path : Path program config (.boot (initial program)) (.finish h es (.final o))) :
    o = .normal 2 := by
  cases o with
  | normal z => exact congrArg Outcome.normal (show z = 2 from verified.outcome path)
  | terminated | fault => exact False.elim (safety path).1.2

end Theseus.Library.Concurrent.Cell
