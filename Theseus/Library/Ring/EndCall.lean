import Theseus.Library.Ring.EndPosition

/-! An invocation of either endpoint follows the actual iterator
path, then destroys the temporary before returning the reference. -/
namespace Theseus.Library.Ring.End
open Logic Logic.Indexed Circular
variable {p : Program} {b : Block} {s : Site} {q : Buffer Int} {m : Memory}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {e : End}

def reference (e : End) (s : Site) (q : Buffer Int) :=
  advance s.base (slot q.capacity q.head (e.index q.count))

def middle (e : End) := e.dest.cost + (e.extra + 10)

theorem cleanup (e : End) (r : Readable s m q b) :
    let out := Method.padded (e.positioned m s.loc q.count) 10
    To p (.live (.leave :: k) vs out) (.live k vs (Method.padded m e.middle)) := by
  intro out
  let f := e.created m
  let temp := e.made m s.loc q.count
  have made : f.Constructed temp := f.after_constructed _ _
  have change : Changes temp out (e.extra + 10) f.owns :=
    (e.moved r).trans (Changes.holes _ _ _)
  have held : IteratorResult.Held f temp := IteratorResult.after_held (nonzero r)
  have now := held.changed change
  obtain ⟨last,path,gone⟩ := IteratorResult.destroy (p := p) (k := .expire :: k) (vs := vs) now
  refine (IteratorResult.leave (change.scopes.trans made.scopes)
    (IteratorResult.lifetime.active now)).trans (path.trans ?_)
  have expired : last.leave = Method.padded m e.middle := IteratorResult.expire made change gone
  rw [← expired]
  exact Segment.one rfl rfl

theorem call_eval (e : End) (link : Header.Linked library p) (r : Readable s m q b)
    (head : q.head < q.capacity) (bound : q.count ≤ q.capacity)
    (positive : 0 < q.count) (limit : q.capacity ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2^31) :
    let mid := body s m
    Segment p (.live (.eval e.call :: .leave :: k) vs mid.enter)
      (.live k (.loc (e.reference s q) :: vs) (Method.padded mid e.middle)) (e.events m) := by
  intro mid
  let i := Source.info e.site .int .lvalue
  let tail := Instr.invoke i derefName [0] :: .leave :: k
  let active := e.positioned mid s.loc q.count
  let f := e.created mid
  have inside : Readable s mid q b := r.inside (arg := .none) (n := 0)
  have next : Readable s active q b := e.untouched inside
  obtain ⟨_,h⟩ := e.position inside
  have slots : active.blocks.size = m.blocks.size + 1 + e.dest.cost + e.extra := by
    rw [show active.blocks.size = mid.blocks.size + e.dest.cost + e.extra from e.size _ _ _]
    rw [show mid.blocks.size = m.blocks.size + 1 from body_size _ _]
  have room : active.blocks.size + 10 ≤ 2^31 := by rw [e.cost_eq] at space; omega
  have events : e.events m = derefEvents active := by
    rw [derefEvents,slots]
    cases e <;> rfl
  have count := Nat.le_trans bound limit
  rw [events]
  refine Arguments.call1.trans ?_
  refine (e.receiver_eval (k := tail) link r positive count (fun m v => phase m v) space).trans ?_
  refine (deref (k := .leave :: k) (i := i) (order := [0]) (stack := .ptr f.site.loc :: vs)
    link h next head bound limit (e.valid positive) rfl (fun m v => phase m v) room).follow ?_
  exact e.cleanup inside

theorem invoke (e : End) (link : Header.Linked library p) (r : Readable s m q b)
    (head : q.head < q.capacity) (bound : q.count ≤ q.capacity)
    (positive : 0 < q.count) (limit : q.capacity ≤ 2^32)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2^31) :
    Segment p (.live (.invoke i e.name order :: k) stack m)
      (.live k (.loc (e.reference s q) :: vs) (Method.padded m e.cost)) (e.events m) := by
  let tail := Instr.jump .ret :: exitCode e.name .int k
  let mid := body s m
  have h := r.receiver
  have plain : isVirtual e.name = false := by cases e <;> rfl
  have room : m.blocks.size + 1 ≤ 2^31 := by rw [e.cost_eq] at space; omega
  refine (Method.enter_checked (arg := .none) (cls := ringName)
    (code := .seq [.block [.ret (some e.result)]]) (result := .int)
    (barrier := true) plain (definition link e)
    (phase _ _) h.runtime room trivial h.mostDerived h.checkCall h.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine Segment.lead (u := .live (.eval e.result :: tail) vs mid) rfl rfl ?_
  refine Segment.lead (u := .live (.eval e.call :: .leave :: tail) vs mid.enter) rfl rfl ?_
  refine (e.call_eval (k := tail) link r head bound positive limit
    (fun m v => phase m v) space).follow ?_
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.loc (e.reference s q) :: vs)
    (Method.padded (Method.frame ringName s.loc .none m) e.middle)) rfl rfl ?_
  rw [show e.cost = e.middle + 1 from e.cost_eq]
  exact (Method.leave_padded (arg := .none) rfl e.middle).trans (Segment.one rfl rfl)

end Theseus.Library.Ring.End
