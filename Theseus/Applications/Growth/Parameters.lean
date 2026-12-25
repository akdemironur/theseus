import Theseus.Library.Mini.ParameterFrame
import Theseus.Applications.Growth.Source
import Theseus.Library.Mini.GrowAPI

/-! Bind the three value arguments and restore the frame on either exit.
Transport uses the old representation laws with actual imported names. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed

def scope (h : Nat) : Scope :=
  {names := [(Syntax.tailArg.id,⟨h+2,0⟩),(Syntax.cap.id,⟨h+1,0⟩),("this",⟨h,0⟩)], owned := [h+2,h+1,h]}

def frame (m : Memory) (s : Site) (n : Nat) (last : Addr) : Memory :=
  ⟨((m.blocks.push (some (Method.self cls s.loc))).push (some (Method.param .int (.num n)))).push
    (some (Method.param ptrTy (.ptr last))),scope m.blocks.size :: m.scopes⟩

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {r : Plan} {q : Mini.State}
  {p : Program} {k : Code} {vs stack : Stack} {order : List Nat} {i : Info}

@[simp] theorem size : (frame m s n last).blocks.size = m.blocks.size+3 := by simp [frame]

theorem prior (lt : j < m.blocks.size) : (frame m s n last).blocks[j]? = m.blocks[j]? := by
  simp only [frame,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem runtime (h : m.constantFloor = none) : (frame m s n last).constantFloor = none := by
  simpa [Memory.constantFloor,frame,scope] using h

theorem ready (h : Ready m s q) : Ready (frame m s n last) s q :=
  h.extend (fun _ lt => prior lt) (runtime h.runtime)

theorem plan (h : PlanAt m r b) : PlanAt (frame m s n last) r b :=
  h.transport (fun _ _ lt => prior lt) (runtime h.layout.direct.runtime)

theorem self : (frame m s n last).blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
  simp only [frame,Array.getElem?_push,Array.size_push]; repeat' first | rfl | omega | split

theorem receiver (h : Ready m s q) : Context (frame m s n last) s q := by
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,self⟩

theorem capacity (rt : m.constantFloor = none) :
    Slot (frame m s n last) ⟨m.blocks.size+1,0⟩ (Method.param .int (.num n)) 0 .int .live (.num n) :=
  ⟨Nat.succ_ne_zero _,by simp only [frame,Array.getElem?_push,Array.size_push]; repeat' first | rfl | omega | split,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
    trivial,runtime rt⟩

theorem pointer (rt : m.constantFloor = none) :
    Slot (frame m s n last) ⟨m.blocks.size+2,0⟩ (Method.param ptrTy (.ptr last))
      0 ptrTy .live (.ptr last) :=
  ⟨Nat.succ_ne_zero _,by simp only [frame,Array.getElem?_push,Array.size_push]; rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
    trivial,runtime rt⟩

theorem enterFunction_eq (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size+3 ≤ 2^31) :
    enterFunction p growName [.ptr s.loc,.num n,.ptr last] k vs m =
      .ok (.live (.exec Syntax.fn.body :: .endCall growName .void :: k) vs (frame m s n last)) := by
  let once := Method.frame cls s.loc .none m
  let twice := Method.frame cls s.loc (.val Syntax.cap.id n) m
  have first : bindParam m.enter (Source.receiver ty) (.ptr s.loc) = .ok once := by
    have bound : ¬m.enter.blocks.size ≥ 2^31 := by change ¬m.blocks.size ≥ 2^31;omega
    simp [Source.receiver,bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have second : bindParam once ⟨Syntax.cap.id,.int,false⟩ (.num n) = .ok twice := by
    have size : once.blocks.size = m.blocks.size+1 := by simp [once,Method.frame,Method.Arg.attach]
    have bound : ¬once.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam twice ⟨Syntax.tailArg.id,ptrTy,false⟩ (.ptr last) = .ok (frame m s n last) := by
    have size : twice.blocks.size = m.blocks.size+2 := by simp [twice,Method.frame,Method.Arg.attach]
    have bound : ¬twice.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have rt : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
  have named := h.layout.vector.direct.recordName
  simp [enterFunction,Syntax.find link,Syntax.shape,rt,named,List.foldlM,first,second,third,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem enter (link : Header.Linked library p) (h : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+3 ≤ 2^31) :
    To p (.live (.invoke i growName order :: k) stack m)
      (.live (Syntax.statements.map Instr.exec ++ .leave :: .endCall growName .void :: k)
        vs (frame m s n last).enter) := by
  refine To.step (u := .live (.exec Syntax.fn.body :: .endCall growName .void :: k)
    vs (frame m s n last)) ?_ rfl (Arguments.seq.trans Arguments.block)
  have method : isMethod p growName = true := by rw [isMethod,Syntax.find link]; rfl
  have active := h.layout.vector.direct
  change [(dispatch p (.invoke i growName order) k stack m).2] = _
  simp [dispatch,show isVirtual growName = false by rfl,invoke,hd,method,enterFunction_eq link h room,
    checked,pop,active.mostDerived,ordinary _ _,active.checkCall (.inl rfl),Bind.bind,Except.bind]

export ParameterFrame (close close_other close_size close_Ready close_plan)

abbrev Returning (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) :=
  ParameterFrame.Returning (scope m.blocks.size).names m s n last out

variable {m out : Memory} {s : Site} {n : Nat} {last : Addr}

theorem returning (rt : m.constantFloor = none)
    (scopes : out.scopes = (frame m s n last).scopes)
    (keep : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 →
      out.blocks[j]? = (frame m s n last).blocks[j]?) : Returning m s n last out :=
  ⟨scopes,(keep _ (by omega) (by omega)).trans self,
    (keep _ (by omega) (by omega)).trans (capacity rt).present,
    (keep _ (by omega) (by omega)).trans (pointer rt).present⟩

variable {m out : Memory} {s t : Site} {n j : Nat} {last : Addr} {b : Budget} {r : Plan}
  {q : Mini.State} {phase : Phase}

theorem frame_dead (dead : m.blocks[j]? = some none) :
    (frame m s n last).blocks[j]? = some none :=
  (prior (Array.getElem?_eq_some_iff.mp dead).choose).trans dead

theorem close_kept (lt : j < m.blocks.size)
    (keep : out.blocks[j]? = (frame m s n last).blocks[j]?) :
    (close m out).blocks[j]? = m.blocks[j]? :=
  (close_other (.inl lt)).trans (keep.trans (prior lt))

theorem close_dead (h : Returning m s n last out) (dead : out.blocks[j]? = some none) :
    (close m out).blocks[j]? = some none := h.preserves dead

theorem immediate (h : m.constantFloor = none) :
    Returning m s n last (frame m s n last) :=
  returning h rfl (fun _ _ _ => rfl)

end Theseus.Applications.Rebuild
