import Theseus.Applications.RestoreDispatch
import CutThrough
import CutRoute

/-! Stronger machine observation accompanying the public Iris contract.
Only this extra semantic comparison consumes the path contract. -/
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework.Cut

def restored (n : Int) (pending k : Code) (vs : Stack) (m : Memory) : Prop :=
  m.load (.loc x) = .ok (.num n) ∧
  m.blocks[obj.block]? = some none ∧ m.blocks[saved.block]? = some none ∧
  ((k = pending ∧ vs = [.num (n+1)]) ∨
   (k = .propagate ex :: pending ∧ vs = [] ∧ m.load ex.loc = .ok (.num (n+1))))

/-- Read the pending initialization and handler from the native entry.
The layout address is the one in the Guard client contract. -/
def continuation (p : Program) : Code :=
  match initial p with
  | .live (.exec (.block [_,_,.attempt (.block (.seq [.decl target init] :: rest)) hs]) :: tail) saved _ =>
    pendingInit init.info target.id
      (rest.map Instr.exec ++ .leave :: .handler hs saved :: .leave :: tail)
  | _ => []

theorem atCall {p : Program} {n y : Int} {order : List Nat} {site : Info} {dst : String}
    {args : Stack} {k : Code} {m : Memory}
    (api : Route p)
    (layout : ∃ id cnt, m = (client id cnt dst (y+1+1)).mem n)
    (same : pendingInit site dst k = continuation p)
    (safe : escapesCleanup ex (pendingInit site dst k) = false)
    (fits : Fits n) (room : n < 2147483647)
    (actual : gather order args = ([.loc x,.num y,.num (y+1)],[]) ∨
      gather order args = ([.loc x,.num (y+1),.num y],[])) :
    Through p (.live (.invoke site fn order :: .initLocal site ⟨dst,.int,false⟩ (addr 3) :: k)
      args m) [event] (restored n (continuation p)) := by
  obtain ⟨id,cnt,rfl⟩ := layout
  let c := client id cnt dst (y+1+1)
  let pc := pendingInit site dst k
  rcases actual with h|h
  · have path := api site order args pc [] c n y (y+1) h safe fits room
    rw [Guard.resume,ite_eq_left (by omega)] at path
    exact Through.arrive path ⟨rfl,rfl,rfl,.inr ⟨by rw [← same],rfl,rfl⟩⟩
  · have path := api site order args pc [] c n (y+1) y h safe fits room
    rw [Guard.resume,ite_eq_right (by omega)] at path
    exact Through.arrive path ⟨rfl,rfl,rfl,.inl ⟨same,rfl⟩⟩

macro "cpp_guard_cut " api:term:arg : tactic =>
  `(tactic| focus
    cpp_before_call
    intro order args actual
    apply atCall $api _ _ _ _ _ actual
    all_goals try rfl
    all_goals try first | decide +kernel | (unfold Fits; decide +kernel)
    all_goals exact ⟨_,_,rfl⟩)

end Theseus.Applications.Restoration
