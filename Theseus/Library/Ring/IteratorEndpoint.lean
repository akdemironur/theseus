import Theseus.Library.Ring.IteratorPublish

/-! The begin and end methods use the same direct result mechanism.
The end index comes from a real nested size() call, whose receiver
retires before the returned object starts its lifetime. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed Circular
variable {f : IteratorResult} {p : Program} {b : Block} {s : Site} {q : Buffer Int}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {n : Nat}

def expression (f : IteratorResult) (a : Addr) :=
  (Method.body ringName a .none f.initial).enter

theorem initial_read (r : Readable s f.before q b) : Readable s f.initial q b := by
  apply r.transport
  · intro j lt
    change j < f.bs.size at lt
    rcases f with ⟨bs,rest,dest⟩
    change j < bs.size at lt
    cases dest <;> simp (disch := omega) only [initial,before,Memory.enter,
      Array.getElem?_push,ite_eq_right]
  · rcases f with ⟨bs,rest,dest⟩
    cases dest <;> exact r.receiver.runtime

theorem space (budget : f.limit) : f.initial.blocks.size + 2 ≤ 2^31 := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> simp [initial,Memory.enter,before,limit,Destination.cost] at * <;> omega

theorem expression_read (r : Readable s f.initial q b) :
    Readable s (f.expression s.loc) q b := by
  have inside := r.inside (n := 0) (arg := .none)
  exact inside.transport (fun _ _ => rfl) inside.receiver.runtime

theorem read_this (r : Readable s f.initial q b) (loc : String) :
    let m := Method.padded (f.expression s.loc) n
    Eval p (Source.readVar loc "this" (.ptr (.record ringName))) m (.ptr s.loc) m := by
  let d : Addr := ⟨f.initial.blocks.size,0⟩
  have bound := (Array.getElem?_eq_some_iff.mp r.receiver.present).choose
  have h : Slot (f.expression s.loc) d (Method.self ringName s.loc) 0 (.ptr (.record ringName))
      .live (.ptr s.loc) :=
    ⟨by simp only [d]; omega,
      by simp [expression,Method.frame,Memory.enter,d,Method.Arg.attach],
      Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.receiver.runtime⟩
  exact eval_read (Eval.var rfl) (Method.slot_pad h) (by intro e; cases e)

theorem parent (r : Readable s f.initial q b) :
    let m := Method.padded (f.expression s.loc) n
    Eval p f.dest.ptrExpr m (.ptr s.loc) m := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest
  · exact read_this r "621:29"
  · exact read_this r "621:29"
  · exact read_this r "636:34"

theorem count (link : Header.Linked library p) (r : Readable s f.initial q b)
    (phase : Object.Ordinary k) (budget : f.limit) :
    let m := f.expression s.loc
    To p (.live (.eval Source.iteratorSize :: k) vs m)
      (.live k (.num q.count :: vs) (Method.padded m 1)) := by
  intro m
  have inside := expression_read r
  have address : Eval p (Source.constAddress "636:26") m (.ptr s.loc) m := by
    apply Object.addressOf
      (Eval.dereference (Eval.cast (read_this (n := 0) r "636:26") (by decide) rfl)
        inside.receiver.designate)
    change (f.expression s.loc).address (.loc s.loc) = .ok (.ptr s.loc)
    simp [Memory.address,inside.receiver.element,inside.direct,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  refine Arguments.call1.trans ((address _ _).trans ?_)
  refine size link inside.receiver inside.size _ [0] (.ptr s.loc :: vs) vs k rfl phase ?_
  simpa [expression,Memory.enter,Method.frame_size,Method.Arg.cost] using space budget

theorem position (link : Header.Linked library p) (r : Readable s f.initial q b)
    (phase : Object.Ordinary k) (budget : f.limit) :
    To p (.live (.eval f.dest.indexExpr :: k) vs (f.expression s.loc))
      (.live k (.num (f.dest.index q.count) :: vs) (f.arguments s.loc)) := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest
  · exact Source.zero_eval _ _ _
  · exact Source.zero_eval _ _ _
  · exact count link r phase budget

theorem ordinary (f : IteratorResult) (i : Info) (phase : Object.Ordinary k) :
    Object.Ordinary (f.destination i k) := by
  unfold destination
  cases f.dest with
  | named _ | first => exact fun m v => phase m v
  | past qualified => cases qualified <;> exact fun m v => phase m v

theorem endpoint (link : Header.Linked library p) (r : Readable s f.before q b)
    (hd : gather order stack = ([.ptr s.loc],vs)) (phase : Object.Ordinary k)
    (budget : f.limit) (dest : Info) :
    To p (.live (.invoke i f.dest.name order :: f.destination dest k) stack f.initial)
      (.live (f.destination dest k) (.loc f.site.loc :: vs)
        (f.after s.loc (f.dest.index q.count))) := by
  have nz : f.bs.size ≠ 0 := by
    have bound := (Array.getElem?_eq_some_iff.mp r.receiver.present).choose
    change _ < f.bs.size at bound
    omega
  have plain : isVirtual f.dest.name = false := by cases f.dest <;> rfl
  have initial := initial_read r
  have h := initial.receiver
  have ordinary := f.ordinary dest phase
  have room : f.initial.blocks.size + 1 ≤ 2^31 := by have := space budget; omega
  let tail := exitCode f.dest.name (.record iteratorName) (f.destination dest k)
  refine (Method.enter_checked (arg := .none) (cls := ringName)
    (code := .seq [.block [.ret (some f.dest.result)]]) (result := .record iteratorName)
    (barrier := true) plain (Source.endpoint_def link f.dest)
    (ordinary _ _) h.runtime room trivial h.mostDerived h.checkCall h.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval f.dest.result :: .jump .ret :: tail) vs
    (Method.body ringName s.loc .none f.initial)) rfl rfl ?_
  refine To.step (u := .live (.eval f.dest.construct :: f.tail dest k) vs
    (f.expression s.loc)) rfl rfl ?_
  refine Arguments.ctor2_first (x := .num (f.dest.index q.count)) ?_
    (parent (n := 0) initial) (parent (n := f.overhead) initial) ?_
  · intro next vs same
    apply position link initial _ budget
    exact fun m v => (same m v).trans (ordinary m v)
  · intro order args hd
    refine To.step ?_ rfl (finish nz r.receiver.runtime)
    exact congrArg (fun state => [state]) (launch link nz r.receiver.runtime budget dest order args hd)


variable {a : Addr} {j : Nat}

theorem after_runtime (runtime : f.before.constantFloor = none) :
    (f.after a j).constantFloor = none := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest <;> exact runtime

theorem after_read (r : Readable s f.before q b) :
    Readable s (f.after a j) q b :=
  r.transport (f.after_constructed a j).prior (after_runtime r.receiver.runtime)

theorem after_index :
    (f.after a j).blocks[f.site.index.block]? = some (some (f.indexAt j true)) := by
  simp (disch := omega) only [ite_eq_right,after,allocated,site,
    Array.getElem?_push,Array.size_push,pair_size]
  rfl

theorem after_parent :
    (f.after a j).blocks[f.site.parent.block]? = some (some (f.parentAt a true)) := by
  simp (disch := omega) only [ite_eq_right,after,allocated,site,
    Array.getElem?_push,Array.size_push,pair_size]
  rfl

theorem cursor (nz : f.bs.size ≠ 0) (runtime : f.before.constantFloor = none) :
    Cursor f.site (f.after a j) a j (f.rootBlock .live) (f.indexAt j true) := by
  have rt := after_runtime (a := a) (j := j) runtime
  exact ⟨⟨f.root_nz nz,f.allocated_root a j .live none,Nat.zero_lt_one,rfl,rfl,rfl,rfl,rt⟩,
    rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨f.start_nz,after_index,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    f.parentAt a true,⟨Nat.succ_ne_zero _,after_parent,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩

end Theseus.Library.Ring.IteratorResult
