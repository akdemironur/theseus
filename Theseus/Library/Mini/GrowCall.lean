import Theseus.Library.Mini.GrowSyntax
import Theseus.Library.Mini.Context
import Theseus.Library.Mini.PlanCall

/-! Entry into copy_and_grow. The three value parameters have
independent automatic storage. The pointer can be null or name a
tracked element, including an element in the source vector. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def scope (h : Nat) : Scope :=
  {names := [("d18",⟨h+2,0⟩),("d17",⟨h+1,0⟩),("this",⟨h,0⟩)], owned := [h+2,h+1,h]}

def frame (m : Memory) (s : Site) (n : Nat) (last : Addr) : Memory :=
  ⟨((m.blocks.push (some (Method.self cls s.loc))).push (some (Method.param .int (.num n)))).push
    (some (Method.param ptrTy (.ptr last))),scope m.blocks.size :: m.scopes⟩

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {r : Plan} {q : State}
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
      .ok (.live (.exec Source.grow.body :: .endCall growName .void :: k) vs (frame m s n last)) := by
  let once := Method.frame cls s.loc .none m
  let twice := Method.frame cls s.loc (.val "d17" n) m
  have first : bindParam m.enter (Source.receiver ty) (.ptr s.loc) = .ok once := by
    have bound : ¬m.enter.blocks.size ≥ 2^31 := by change ¬m.blocks.size ≥ 2^31;omega
    simp [Source.receiver,bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have second : bindParam once ⟨"d17",.int,false⟩ (.num n) = .ok twice := by
    have size : once.blocks.size = m.blocks.size+1 := by simp [once,Method.frame,Method.Arg.attach]
    have bound : ¬once.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam twice ⟨"d18",ptrTy,false⟩ (.ptr last) = .ok (frame m s n last) := by
    have size : twice.blocks.size = m.blocks.size+2 := by simp [twice,Method.frame,Method.Arg.attach]
    have bound : ¬twice.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have rt : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
  have named := h.layout.vector.direct.recordName
  simp [enterFunction,Source.grow_def link,Source.grow,rt,named,List.foldlM,first,second,third,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem enter (link : Header.Linked library p) (h : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+3 ≤ 2^31) :
    To p (.live (.invoke i growName order :: k) stack m)
      (.live (Source.growBody.map Instr.exec ++ .leave :: .endCall growName .void :: k)
        vs (frame m s n last).enter) := by
  refine To.step (u := .live (.exec Source.grow.body :: .endCall growName .void :: k)
    vs (frame m s n last)) ?_ rfl (Arguments.seq.trans Arguments.block)
  have method : isMethod p growName = true := by rw [isMethod,Source.grow_def link]; rfl
  have active := h.layout.vector.direct
  change [(dispatch p (.invoke i growName order) k stack m).2] = _
  simp [dispatch,show isVirtual growName = false by rfl,invoke,hd,method,enterFunction_eq link h room,
    checked,pop,active.mostDerived,ordinary _ _,active.checkCall (.inl rfl),Bind.bind,Except.bind]

end Theseus.Library.Mini.Grow
