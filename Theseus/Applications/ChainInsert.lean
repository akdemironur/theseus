import Theseus.Applications.ChainPair
import Theseus.Framework.AllocatingMethod

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed
variable {m : Memory} {s : Site} {xs : List Node} {x : Int} {p : Program}
  {i : Info} {k : Code} {vs args : Stack} {order : List Nat}

theorem insertPath (link : Header.Linked library p) (h : Ready m s xs)
    (given : gather order args = ([.ptr s.loc,.num x],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 8 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) args m)
      (.live k (.unit :: vs) (pushed m s xs x)) := by
  let arg := Method.Arg.val inputId x
  have ne : arg.distinct := by change inputId ≠ "this"; decide
  let f := creating m s xs x
  have env := (Environment.frame (arg := arg) h ne).enter.enter
  have fresh := (allocated (x := x) h).enter
  refine Definition.mutator (d := pushDecl.link link) (arg := arg)
    rfl rfl (show pushName ≠ "main" by decide) (callable h (.inl rfl)) dispatch
    (by change m.blocks.size + 2 ≤ 2^31; omega) trivial given _ ?_ rfl (releasedFrame h)
  apply cleanupAssignment (out := f.allocated) (v := .ptr (newNode m x).loc)
  · rw [← newRoot (s := s) (xs := xs)]
    let z := Pair.Allocation.mk parameters f.mem f.value f.tail
    have room : z.object.root + 6 ≤ 2^31 := by
      simpa [z,f,Pair.Allocation.object,creating,Method.body,Method.Arg.cost,Nat.add_assoc] using space
    apply Pair.Allocation.make (f := z) rfl rfl (by change parameters.ctor ≠ "main"; decide) (pairSelected link)
      (by simp [z,f,Pair.Allocation.object,creating,Method.body,Method.Arg.cost])
      env.self.runtime room
    · let d : Addr := ⟨m.blocks.size+1,0⟩
      have name : f.mem.enter.lookup inputId = .ok (.loc d) := by
        simp [f,creating,Method.body,Method.frame,Method.scope,Method.Arg.names,Memory.enter,
          Memory.lookup,List.findSome?,List.lookup,d]
        rfl
      have slot : Slot f.mem.enter d (Method.param .int (.num x)) 0 .int .live (.num x) := by
        refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.runtime⟩
        simp only [f,d,creating,Method.body,Method.frame,Method.Arg.attach,Memory.enter,
          Array.getElem?_push,Array.size_push,↓reduceIte]
      exact eval_read (Eval.var name) slot (by intro eq; cases eq)
    · exact (receiver (env.inside h (.inl rfl))).read (env.slot h.field) (by intro eq; cases eq)
  · exact (receiver (fresh.inside h (.inl rfl))).project
  · exact fresh.slot h.field

end Theseus.Applications.Nodes
