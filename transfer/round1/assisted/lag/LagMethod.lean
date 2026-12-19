import LagSlide

noncomputable section
namespace Transfer.Lag
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {s : Item} {x : Int} {id : String}
  {i : Info} {order : List Nat} {k : Code} {args vs : Stack}

abbrev base (m : Memory) (s : Item) (x : Int) :=
  Fresh.base m shape.name (loc s.root) argName x

def localName := match mutator.fn.body with
  | .seq [.block (.seq [.decl a _] :: _)] => a.id
  | _ => ""

theorem firstDropped (h : Live m s) : Left (released m s) s .live := by
  apply MemberSlot.transport h.first _ (dropped_runtime h.rt _)
  intro j _ eq
  exact h.retain (by simp [loc] at eq; omega)

theorem lastDropped (h : Live m s) : Right (released m s) s .live := by
  apply MemberSlot.transport h.last _ (dropped_runtime h.rt _)
  intro j _ eq
  exact h.retain (by simp [loc] at eq; omega)

theorem lastShifted (h : Live m s) : Right (shift m s) s .live := by
  apply MemberSlot.transport (out := shift m s) (lastDropped h) _ (dropped_runtime h.rt _)
  intro j _ eq
  simp [loc] at eq
  simp [shift, put, loc, show s.root+1 ≠ j by omega]

theorem slidePath (h : Live m s) (link : Header.Linked library p)
    (room : m.blocks.size + 4 ≤ 2^31) (ordinary : Object.Ordinary k)
    (given : gather order args = ([.ptr (loc s.root),.num x],vs)) :
    To p (.live (.invoke i sample.name order :: k) args m)
      (.live k (.unit :: vs) (advance m s x)) := by
  suffices ∀ {ss : List Stmt},
      (mutator.link link).fn = ⟨sample.name,
        ⟨"this",.ptr (.record shape.name),false⟩ :: (Arg.val argName x).params,.void,.seq [.block ss],false⟩ →
      Flow p ss (base m s x).enter (Fresh.memory (base (writeNew m s) s x) localName x) →
      To p (.live (.invoke i sample.name order :: k) args m)
        (.live k (.unit :: vs) (advance m s x)) by
    apply this rfl
    have nz := (Array.getElem?_eq_some_iff.mp h.zero).choose
    have name : (base m s x).lookup argName = .ok (.loc ⟨m.blocks.size+1,0⟩) := by
      simp [base,Fresh.base,frame,scope,Arg.names,Memory.lookup,List.lookup]
      rfl
    have input : argName ≠ "this" := by decide
    have free : localName ≠ "this" := by decide
    have rcv : Fresh.Receiver (base m s x) shape.name (loc s.root) :=
      .base (by omega) h.rt input
    have gone : Fresh.Receiver (base (released m s) s x) shape.name (loc s.root) :=
      .base (by rw [released,dropped_size]; omega) (dropped_runtime h.rt _) input
    have spun : Fresh.Receiver (base (shift m s) s x) shape.name (loc s.root) :=
      .base (by rw [shift_size]; omega) (dropped_runtime h.rt _) input
    have size : (base m s x).blocks.size = m.blocks.size+2 := MemberSlot.frameSize _ _ _ _
    have size' : (base (shift m s) s x).blocks.size = m.blocks.size+2 := by
      rw [base,Fresh.base,MemberSlot.frameSize,shift_size]; rfl
    have own : Disposable (base m s x) false .int 1 (ref s.model.1) :=
      h.old.ok.transport (fun _ _ lt => Library.Method.prior lt)
    refine Flow.next (Fresh.declare (id := localName) rfl (by rw [size]; omega)
      (by rw [size]; omega) (by decide) name (Fresh.valSlot h.rt)) ?_
    refine Flow.next (Fresh.drop own (ReceiverField.read (Fresh.project (Fresh.keep h.first) rcv free)
      (Fresh.slot (Fresh.keep h.first).cell) (by intro e; cases e))) ?_
    rw [base,Fresh.dropBase h.old.ok]
    refine Flow.next (Fresh.assign (Fresh.keep (firstDropped h)) gone free
      (ReceiverField.read (Fresh.project (Fresh.keep (lastDropped h)) gone free)
        (Fresh.slot (Fresh.keep (lastDropped h)).cell) (by intro e; cases e))) ?_
    erw [Fresh.writeBase (firstDropped h).cell]
    refine Flow.next (Fresh.assign (Fresh.keep (lastShifted h)) spun free
      (Fresh.read (by erw [size']; omega) (Library.Method.runtime (arg := .val argName x) (a := loc s.root) (cls := shape.name) (lastShifted h).direct.runtime))) ?_
    erw [Fresh.writeBase (lastShifted h).cell]
    apply Flow.endAt
    have fresh : Fresh.fresh (base (shift m s) s x) = loc (m.blocks.size+3) := by
      unfold Fresh.fresh
      rw [size']
      rfl
    erw [fresh]
    rfl
  intro ss defn run
  have found := (mutator.link link).found
  rw [defn] at found
  have root := h.first.direct
  refine (Library.Method.enter (arg := .val argName x) (fn := sample.name) rfl found ordinary h.rt
    (by change m.blocks.size + 2 ≤ _; omega) trivial root.mostDerived (root.checkCall (.inl rfl))
    root.recordName given).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((run _ _).trans (Fresh.endLocal.trans ?_)))
  refine To.step (u := .live (.leave :: k) (.unit :: vs)
    (Fresh.pushed (padded (base (writeNew m s) s x) 1) x)) ?_ rfl ?_
  · change [fallthrough sample.name .void _ _ _] = _
    simp [fallthrough,show sample.name ≠ "main" by decide]
    rfl
  have equal : (Fresh.pushed (padded (base (writeNew m s) s x) 1) x).leave = advance m s x :=
    Fresh.finish
  rw [← equal]
  apply Arguments.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,Fresh.pushed,Dynamic.install,padded,base,Fresh.base,frame,scope,empty]

theorem number (fits : Fits x) (position : String) :
    Eval p (.lit ⟨.int,.prvalue,position⟩ x) m (.num x) m := by
  have converted : literal ⟨.int,.prvalue,position⟩ x = .num x := by
    change convert .int x = _
    have z := arithmetic_int fits
    simp [arithmetic] at z
    split at z <;> simp_all
  rw [← converted]
  exact Eval.lit

theorem mutate (link : Header.Linked library p) : Class.IntCall p view sample := by
  constructor
  intro i l id pos arg a n x fits _ room m γ k vs h name size _ _ ordinary
  change Live m a at h
  subst n
  refine Invocation.unary (a := loc a.root) (v := .num x) ?_
    (Object.addressOf (Eval.var name) h.first.direct.address) (number fits arg)
  intro i' order args given
  apply Rule.lift (exit := .value .unit) (out := advance m a x) (word := [])
    (slidePath h link room ordinary given)
  have after := h.advanceTo fits
  iintro H
  imod exchange h after (fun _ => funded) (fun _ => idle) $$ H with ⟨W,Y⟩
  imodintro
  iframe W
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,scopes,after.rt,h.edited fits⟩
  unfold moved
  iexact Y
end Transfer.Lag
