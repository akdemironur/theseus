import Theseus.Library.Mini.NoGrowSteps
import Theseus.Library.Mini.WrapperCall

/-! The shared two-parameter frame under the second nested block,
both for an ordinary reserve and when unwinding a length error. -/
namespace Theseus.Library.Mini.Reserve
open Logic Logic.Indexed

def inner (m : Memory) (s : Site) (id : String) (n : Int) := (localMem s (.val id n) m).enter
def tail (name : String) (k : Code) := Instr.leave :: .leave :: .endCall name .void :: k

variable {p : Program} {m out : Memory} {s : Site} {q : State}
  {n : Int} {id : String} {k : Code} {vs : Stack}

theorem frame (h : Ready m s q) : Wrapper.Frame m (inner m s id n) :=
  ⟨by simp [inner,Method.frame,Method.Arg.attach,Memory.enter],
   fun _ lt => Method.prior lt,Method.runtime (cls := cls) (a := s.loc) (arg := .val id n) h.runtime⟩

theorem receiver (h : Ready m s q) (distinct : id ≠ "this") (pos : String) :
    Eval p (Source.addr pos ty (Source.self pos)) (inner m s id n) (.ptr s.loc) (inner m s id n) := by
  have ready : Ready (inner m s id n) s q := h.body.enter
  have here : Inside (inner m s id n) s q :=
    ⟨ready.vector,(h.vector.inside (arg := .val id n) distinct).receiver⟩
  exact Object.addressOf (here.self pos) ready.layout.vector.direct.address

theorem value (h : Ready m s q) (pos : String) :
    Eval p (Source.readVar pos id) (inner m s id n) (.num n) (inner m s id n) := by
  have f := frame (id := id) (n := n) h
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have name : (inner m s id n).lookup id = .ok (.loc d) := by
    simp [inner,Method.frame,Method.scope,Method.Arg.names,Memory.enter,Memory.lookup,
      List.findSome?,List.lookup,d]
    rfl
  have slot : Slot (inner m s id n) d (Method.param .int (.num n)) 0 .int .live (.num n) :=
    ⟨by simp [d], by simp only [d,inner,Method.frame,Method.Arg.attach,Memory.enter,
        Array.getElem?_push,Array.size_push,↓reduceIte],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,f.runtime⟩
  exact eval_read (Eval.var name) slot (by intro e; cases e)

theorem leaves (intact : Wrapper.Intact m (inner m s id n) out) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave.actions = [] ∧
    out.leave.leave.leave = Wrapper.close m out := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have arg : out.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n))) :=
    (intact.kept _ (by omega) (by omega)).trans
      (by simp only [inner,Method.frame,Method.Arg.attach,Memory.enter,Array.getElem?_push,Array.size_push,↓reduceIte])
  have self : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) :=
    (intact.kept _ (by omega) (by omega)).trans
      (by simp [inner,Method.frame,Method.Arg.attach,Memory.enter,Array.getElem?_push])
  refine ⟨by simp [Memory.actions,intact.scopes,inner,Memory.enter,empty],
    by simp [Memory.actions,Memory.leave,intact.scopes,inner,Memory.enter,empty],
    by simp [Memory.actions,Memory.leave,intact.scopes,inner,Memory.enter,Method.frame,Method.scope,empty],?_⟩
  simp only [Memory.leave,intact.scopes,inner,Method.frame,Method.scope,Memory.enter]
  let old : Memory := ⟨out.blocks,m.scopes⟩
  let mid : Memory := ⟨out.blocks.setIfInBounds (m.blocks.size+1) none,m.scopes⟩
  have first : mid.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    simp (disch := omega) [mid,self,Array.getElem?_setIfInBounds_ne]
  change Method.release (Method.release old (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param (m := old) arg]
  exact Method.release_param (m := mid) (t := .ptr ty) (v := .ptr s.loc) first

theorem cleanup : Wrapper.Cleanup p m (inner m s id n) (tail reserveName k) k vs := by
  constructor
  · intro out intact
    obtain ⟨a,b,c,back⟩ := leaves intact
    rw [← back]
    refine To.step (u := .live (tail reserveName k) vs out) rfl rfl ?_
    refine (To.leave a).trans ((To.leave b).trans ?_)
    exact To.step (u := .live (.leave :: k) (.unit :: vs) out.leave.leave) rfl rfl (To.leave c)
  · intro out ex intact
    obtain ⟨a,b,c,back⟩ := leaves intact
    rw [← back]
    refine (Arguments.propagate (rest := .leave :: .endCall reserveName .void :: k) rfl a).trans ?_
    exact (Arguments.propagate (rest := .endCall reserveName .void :: k) rfl b).trans
      (Arguments.propagate rfl c)

end Theseus.Library.Mini.Reserve
