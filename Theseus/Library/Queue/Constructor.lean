import Theseus.MemoryLaws
import Theseus.Library.Queue.Fields

/-! Retire the three parameters, register the now live object with its
enclosing scope and complete the original local declaration. -/

namespace Theseus.Library.Queue.Fresh
open Logic Logic.Indexed

private theorem retire_three (bs : Object.StorageMap) (a b c : Block) :
    (((((bs.push (some a)).push (some b)).push (some c)).setIfInBounds (bs.size+2) none).setIfInBounds
      (bs.size+1) none).setIfInBounds bs.size none =
    ((bs.push none).push none).push none := by
  simp (disch := omega) [Array.setIfInBounds,Array.set_push,Nat.add_assoc]

private theorem pop_three {a b c : Nat} {m : Memory} {sc : Scope} {rest : List Scope}
    (scopes : m.scopes = sc :: rest) (owned : sc.owned = [a,b,c]) :
    m.leave = Method.release (Method.release (Method.release ⟨m.blocks,rest⟩ a) b) c := by
  simp only [Memory.leave,scopes,owned,List.foldl_cons,List.foldl_nil]
  rfl

private theorem retire_params (f : Fresh) (n : Nat) :
    (f.stage n 4).leave = f.completed n := by
  let start := Memory.mk (f.stage n 4).blocks (f.named :: f.rest)
  let step := fun (m : Memory) (id : Nat) => {m with blocks := m.blocks.setIfInBounds id none}
  let second := step start (f.bs.size+7)
  let third := step second (f.bs.size+6)
  have length : start.blocks[f.bs.size+7]? = some (some (lengthArg n)) := by
    simp only [start,stage,objects,Array.getElem?_push,Array.size_push]
    rfl
  have ptr : second.blocks[f.bs.size+6]? = some (some f.pointer) := by
    simp only [second,step,Array.getElem?_setIfInBounds_ne
      (by omega : f.bs.size+7 ≠ f.bs.size+6),start,stage,objects,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have self : third.blocks[f.bs.size+5]? = some (some f.receiver) := by
    simp only [third,second,step,Array.getElem?_setIfInBounds_ne
      (by omega : f.bs.size+7 ≠ f.bs.size+5),Array.getElem?_setIfInBounds_ne
      (by omega : f.bs.size+6 ≠ f.bs.size+5),start,stage,objects,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  rw [pop_three (sc := f.paramScope) (rest := f.named :: f.rest) (a := f.bs.size+7)
      (b := f.bs.size+6) (c := f.bs.size+5) rfl rfl]
  rw [Method.release_param (t := .int) (v := .num n) length]
  change Method.release (Method.release second (f.bs.size+6)) (f.bs.size+5) = _
  rw [Method.release_param (t := .ptr .int) (v := .ptr f.base) ptr]
  change Method.release third (f.bs.size+5) = _
  rw [Method.release_param (t := .ptr ty) (v := .ptr f.site.loc) self]
  have eq := retire_three (f.objects n f.building 4) f.receiver f.pointer (lengthArg n)
  rw [show (f.objects n f.building 4).size = f.bs.size + 5 by simp [objects]] at eq
  exact congrArg (fun bs => Memory.mk bs (f.named :: f.rest)) eq

theorem publish (f : Fresh) (n : Nat) : (f.completed n).onExit "" (.loc f.site.loc) = f.after n := by
  have pres : (f.completed n).blocks[f.site.root]? = some (some f.building) := by
    simp only [completed,allocated,objects,site,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,Site.loc,pres,
    show (f.completed n).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((f.completed n).blocks.setIfInBounds f.bs.size (some f.site.header))
    (f.scheduled :: f.rest) = _
  simp [completed,after,allocated,objects,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

variable {p : Program} {f : Fresh} {n : Nat} {i : Info} {arg cap : Expr}

theorem exec (link : Header.Linked library p) (type : i.ty = ty)
    (value : Eval p arg f.destination (.ptr f.base) f.destination)
    (count : Eval p cap f.destination (.num n) f.destination)
    (r : Range f.before f.base n) (budget : f.bs.size + 8 ≤ 2^31) :
    Exec p (f.stmt i arg cap) f.before (f.after n) := by
  intro k vs
  let K := Instr.initLocal i f.binding f.site.loc :: k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i ctorName [arg,cap]) :: K)
    vs f.destination) ?_ rfl ?_
  · change [startLocal f.binding (.construct i ctorName [arg,cap]) k vs f.before] = _
    unfold startLocal
    rw [reserve budget]
    rfl
  refine (Initializer.two value count (launch link r budget type k vs)).trans ?_
  refine (init_body r (p := p) (f.continuation i k) vs).trans ?_
  refine To.step (u := .live (.leave :: .drop :: f.next i k) (.unit :: vs) (f.stage n 4))
    rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,paramScope,empty]
  rw [retire_params]
  refine To.step (u := .live (f.next i k) vs (f.completed n)) rfl rfl ?_
  refine (To.register "" (.loc f.site.loc)).trans ?_
  rw [publish]
  refine Segment.one ?_ rfl
  have phase : (f.after n).phaseAt f.site.root = some .live := by
    simp [Memory.phaseAt,show f.site.root ≠ 0 from nz r,f.after_root n]
    rfl
  change [finishLocal i f.binding f.site.loc k (.loc f.site.loc :: vs) (f.after n)] = _
  have same : (Value.loc f.site.loc == Value.loc f.site.loc) = true := by
    change ((f.bs.size == f.bs.size) && true) = true
    simp
  simp only [finishLocal,pop,checked,phase,same,binding,ty,Bind.bind,Except.bind,
    show f.site.loc.block = f.site.root from rfl]
  rfl

end Theseus.Library.Queue.Fresh
