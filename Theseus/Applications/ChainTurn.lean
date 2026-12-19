import Theseus.Framework.Projection
import Theseus.Applications.ChainCursor
import Theseus.Library.IntList.Library

namespace Theseus.Applications.Nodes
open Framework Framework.Part Library Library.IntList Logic Logic.Indexed

def turnDecl := cpp_select% (definition library reverseName)
def outerVar := cpp_select% (binding (cpp_select% (statement turnDecl.fn.body 0)))
abbrev prevId := outerVar.1.id

def stop (m : Memory) (s : Site) : List Node → List Node → Memory
  | [],_ => m
  | n::xs,ys => stop (IntList.flip m s n xs ys) s xs (n::ys)

theorem finish {m : Memory} {s : Site} {xs ys : List Node} (h : Turn m s xs ys) :
    Ready (stop m s xs ys) s [] ∧
    stitch m s xs ys = publish (stop m s xs ys) s (xs.reverse ++ ys) := by
  induction xs generalizing m ys with
  | nil => exact ⟨h.pending,rfl⟩
  | cons n xs ih => simpa [stitch,stop] using ih h.step

def Turning (s : Site) (all : List Node) (last : Memory) (xs : List Node) (cur : Memory) :=
  ∃ m ys count, cur = resumeAt m s prevId ys count ∧ Turn m s xs ys ∧ Guarded m ∧
    m.blocks.size + 2 + all.length ≤ 2^31 ∧ count + xs.length = all.length ∧
    xs.reverse ++ ys = all.reverse ∧ stop m s xs ys = last

variable {m : Memory} {s : Site} {xs : List Node}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {args vs : Stack}

theorem stableTurn (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (given : gather order args = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    Stable p (.live (.invoke i reverseName order :: k) args m)
      (.live k (.unit :: vs) (reversed m s xs)) := by
  have ne : prevId ≠ "this" := by decide
  apply Definition.stableMethod (d := turnDecl.link link)
    (mid := resumeAt (stitch m s xs []) s prevId xs.reverse xs.length)
    rfl rfl (show reverseName ≠ "main" by decide) (callable h (.inl rfl)) dispatch (by omega) given
  case close => exact fun _ _ => parked.leave
  apply Silent.next (mid := resumeAt m s prevId [] 0)
  · apply PointerLocal.stable_declare (by simp only [frame_size,Method.Arg.cost]; omega)
      (nz (Environment.frame (arg := .none) h trivial))
    exact Stable.Eval.cast Stable.Eval.lit (by decide) rfl
  apply Silent.next (mid := resumeAt (stop m s xs []) s prevId xs.reverse xs.length)
  · apply While.stable (xs := xs) (Turning s xs (stop m s xs []))
    · exact ⟨m,[],0,rfl,h.turn,g,space,Nat.zero_add _,List.append_nil _,rfl⟩
    · rintro ys _ ⟨u,done,r,rfl,turn,valid,_⟩
      have env := under turn.pending ne done r
      have ctx := env.inside turn.pending (.inl rfl)
      apply NullTest.stable (base (env.ready turn.pending).chain) (env.guard valid)
        rfl (fun _ _ => rfl)
      · exact (receiver ctx).stableRead ctx.head (by intro eq; cases eq)
      · exact Stable.Eval.cast Stable.Eval.lit (by decide) rfl
    · rintro node ys _ ⟨u,done,r,rfl,turn,valid,limit,cost,identity,final⟩
      refine ⟨resumeAt (IntList.flip u s node ys done) s prevId (node::done) (r+1),
        ⟨_,_,_,rfl,turn.step,turn.flip_writes.dead 0 valid,
          by rw [turn.flip_writes.size]; omega,by simp at cost; omega,
          by simpa using identity,final⟩,?_⟩
      have env := under turn.pending ne done r
      have free : (resumeAt u s prevId done r).blocks.size < 2^31 := by
        simp only [resumeAt,parked,savedPtr,padded_size,place_size,frame_size,Method.Arg.cost]
        simp at cost
        omega
      apply Silent.localPointer (a := node.loc)
        (mid := resumeAt (IntList.flip u s node ys done) s prevId (node::done) r) free (nz env)
      · refine (receiver ((env.place ?_ _).inside turn.pending (.inl rfl))).stableRead
          (PointerLocal.slot _ _ (env.slot turn.pending.headSlot)) (by intro eq; cases eq)
        decide
      apply Silent.next
      · refine (receiver ((env.place ?_ _).inside turn.pending (.inl rfl))).stableWrite
          (z := .ptr (top ys)) (PointerLocal.slot _ _ (env.slot turn.pending.headSlot)) ?_
        · decide
        have seen := (env.ready turn.pending).first
        refine Stable.eval_read (a := node.next) (Stable.Eval.member (v := .loc node.loc) (Stable.Eval.dereference
          (PointerLocal.stable_read (nz env) env.self.runtime) ?_) ?_) (PointerLocal.slot _ _ seen.next) (by intro eq; cases eq)
        · refine (((env.place ?_ _).ready turn.pending).first).designate; decide
        · refine (((env.place ?_ _).ready turn.pending).first).link; decide
      unfold savedPtr
      rw [PointerLocal.commute _ _ _ (env.slot turn.pending.headSlot),through turn.pending.headSlot]
      have held := turn.pending.held
      have moved := under turn.pending.advance ne done r
      have focus := held.transport (fun _ own => moved.prior _
        (Nat.lt_of_le_of_lt own.2 held.layout.bound)) moved.self.runtime
      apply Silent.next
      · apply Stable.Exec.discard
        refine Stable.eval_assign (Stable.eval_read (Stable.Eval.var ?_) (PointerLocal.slot _ _
          (positioned (ys := done) (count := r) turn.pending.advance)) (by intro eq; cases eq))
          (Stable.Eval.member (v := .loc node.loc) (Stable.Eval.dereference (PointerLocal.stable_read (nz moved)
            moved.self.runtime) ?_) ?_) (PointerLocal.slot _ _ focus.next)
        · apply visible; decide
        · exact (focus.transport (fun _ own => PointerLocal.prior _ _
            (Nat.lt_of_le_of_lt own.2 focus.layout.bound)) (PointerLocal.runtime _ _ focus.data.runtime)).designate
        · exact (focus.transport (fun _ own => PointerLocal.prior _ _
            (Nat.lt_of_le_of_lt own.2 focus.layout.bound)) (PointerLocal.runtime _ _ focus.data.runtime)).link
      erw [redirect turn.pending ne]
      have after := under turn.step.pending ne done r
      apply Silent.next
      · apply Stable.Exec.discard
        refine Stable.eval_assign (PointerLocal.stable_read (nz after) after.self.runtime)
          (Stable.Eval.var ?_) (PointerLocal.slot _ _ (positioned turn.step.pending))
        apply visible; decide
      exact Silent.done (recorded turn.step.pending)
    · rintro _ ⟨u,done,r,rfl,_,_,_,cost,identity,final⟩
      simp only [List.reverse_nil,List.nil_append] at identity
      change u = stop m s xs [] at final
      simp only [List.length_nil,Nat.add_zero] at cost
      rw [identity,final,cost]
  have endAt := finish h.turn
  rw [endAt.2,List.append_nil]
  apply Silent.next
  · have env := under endAt.1 ne xs.reverse xs.length
    have ctx := env.inside endAt.1 (.inl rfl)
    apply (receiver ctx).stableWrite (z := .ptr (top xs.reverse)) ctx.head
    exact Stable.eval_read (Stable.Eval.var parked.lookup)
      (positioned endAt.1) (by intro eq; cases eq)
  apply Silent.done
  exact through endAt.1.field

theorem reversePath (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (given : gather order args = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    To p (.live (.invoke i reverseName order :: k) args m)
      (.live k (.unit :: vs) (reversed m s xs)) :=
  (stableTurn link h g given dispatch space).to

/-- The inventory is preserved at every step up to the call boundary,
    including evaluations of both orders of the loop comparison. -/
theorem reverseSilent {u v : State} (link : Header.Linked library p)
    (h : Ready m s xs) (g : Guarded m) (given : gather order args = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31)
    (earlier : Stable.Before p (.live k (.unit :: vs) (reversed m s xs))
      (.live (.invoke i reverseName order :: k) args m) u)
    (inside : u ≠ .live k (.unit :: vs) (reversed m s xs)) (go : Step p .all u v) :
    AllocationTrace.observe u v = [] :=
  (stableTurn link h g given dispatch space).silent earlier inside go

end Theseus.Applications.Nodes
