import Theseus.Library.Mini.RelocateLoop
import Theseus.Library.Mini.RelocateRollback

/-! The loop index starts its lifetime only after all checks succeed.
The placeholder vector owns exactly the new table and element roots
that will be published, independently of the changing payloads. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def indexed (m : Memory) (q : State) (n j : Nat) : Scope :=
  let sc := (temp m q n).f.scheduled
  {sc with names := ("d31",⟨j,0⟩) :: sc.names, owned := j :: sc.owned}

def beginMove (m mid : Memory) (q : State) (n : Nat) : Memory :=
  ⟨mid.blocks.push (some (counter 0)),indexed m q n mid.blocks.size :: m.scopes⟩

variable {p : Program} {m mid out : Memory} {s : Site} {q u : State} {b : Budget}
  {n j : Nat} {k : Code} {vs : Stack}

theorem owned (m : Memory) (q : State) (n j : Nat) :
    (indexed m q n j).owned = [j,(site m).root] := by
  simp [indexed,temp,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,site,Site.loc]

@[simp] theorem begin_size :
    (beginMove m mid q n).blocks.size = mid.blocks.size+1 := by simp [beginMove]

theorem begin_prior (lt : j < mid.blocks.size) :
    (beginMove m mid q n).blocks[j]? = mid.blocks[j]? := by
  simp [beginMove,Array.getElem?_push,Nat.ne_of_lt lt]

namespace Frontier

theorem declare_index (a : Frontier m mid s q u n b) (room : mid.blocks.size+1 ≤ 2^31) :
    Exec p index mid (beginMove m mid q n) := by
  have size := a.size
  have eq : mid = ⟨mid.blocks,(temp m q n).f.scheduled :: m.scopes⟩ := by rw [← a.scope]
  let d : Automatic.Site := ⟨"d31",mid.blocks,(temp m q n).f.scheduled,m.scopes⟩
  have step := Automatic.Site.declareInt (p := p) (s := d)
    (loc := "examples/library/mini_vector.hpp:136:13") (z := 0)
    (show mid.blocks.size ≠ 0 by omega) (show mid.blocks.size < 2^31 by omega) (by unfold Fits;decide)
  rw [eq]
  exact step

theorem move_frame (a : Frontier m mid s q u n b) (len : u.size = q.size) :
    Frame (beginMove m mid q n) s q (site m) u mid.blocks.size 0 (pay b (u.size+1)) := by
  let z := beginMove m mid q n
  have rt : z.constantFloor = none := a.base.ready.runtime
  have nz : mid.blocks.size ≠ 0 := by have := a.size;omega
  have old : Ready z s q := a.old.extend (fun _ => begin_prior) rt
  have tmp : Ready z (site m) u := a.tmp.extend (fun _ => begin_prior) rt
  have plan : PlanAt z q.plan (pay b (u.size+1)) := a.plan.transport (fun _ _ => begin_prior) rt
  obtain ⟨r,look,nz',away,here⟩ := a.base.context.bound
  have name : z.lookup "this" = .ok (.loc ⟨r,0⟩) := look
  have before := (Array.getElem?_eq_some_iff.mp here).choose
  have lt : r < mid.blocks.size := by rw [a.size]; omega
  have present : z.blocks[r]? = some (some (Method.self cls s.loc)) :=
    (begin_prior lt).trans ((a.earlier before (fun pl => away (.inr pl))).trans here)
  have ctx : Context z s q := ⟨r,name,nz',away,present⟩
  have slot : Slot z ⟨mid.blocks.size,0⟩ (counter 0) 0 .int .live (.num 0) :=
    ⟨nz,by simp [z,beginMove],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
  refine ⟨⟨old,tmp,plan,a.legal,a.shared,a.cap.symm ▸ a.space,a.apart,rfl,ctx⟩,
    len,rfl,slot,⟨a.old.outside,a.tmp.outside⟩,r,name,nz',away,?_,Nat.ne_of_gt lt,present⟩
  rintro (own|pl)
  · exact Nat.not_lt_of_ge (a.fresh _ own) before
  exact away (.inr (a.shared ▸ pl))

end Frontier

structure Moved (m mid out : Memory) (s : Site) (q u v w : State) (n : Nat) (b : Budget) : Prop where
  front : Frontier m mid s q u n b
  length : u.size = q.size
  change : Changes (beginMove m mid q n) out q.size (writes q u mid.blocks.size)
  old : q.SameStorage v
  tmp : u.SameStorage w
  frame : Frame out s v (site m) w mid.blocks.size q.size (pay b (u.size+1))
  values : w.contents = q.contents
  emptied : v.contents = List.replicate q.size 0

theorem move (link : Header.Linked library p) (a : Frontier m mid s q u n b)
    (len : u.size = q.size) (ordinary : Object.Ordinary k) (room : mid.blocks.size+1+q.size ≤ 2^31) :
    ∃ out v w, Moved m mid out s q u v w n b ∧
      To p (.live (.exec index :: .exec loop :: k) vs mid) (.live k vs out) := by
  obtain ⟨after,v,w,run,post⟩ := move_loop (vs := vs) link (a.move_frame len) ordinary
    (by rwa [begin_size])
  obtain ⟨change,old,tmp,frame,values,emptied⟩ := post
  exact ⟨after,v,w,⟨a,len,change,old,tmp,frame,values,emptied⟩,
    (a.declare_index (by omega) _ _).trans run⟩

end Theseus.Library.Mini.Relocate
