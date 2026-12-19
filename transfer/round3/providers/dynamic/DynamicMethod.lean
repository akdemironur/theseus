import DynamicAct

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {a : Item} {x : Int}

theorem withFresh {id : String} {init : Expr} {ss : List Stmt} {out : Memory}
    (decl : Exec p (.seq [.decl ⟨id,.ptr .int,false⟩ init]) m.enter (Fresh.memory m id x))
    (tail : Flow p ss (Fresh.memory m id x) (Fresh.memory out id x)) :
    Exec p (.block (.seq [.decl ⟨id,.ptr .int,false⟩ init] :: ss)) m
      (Fresh.pushed (padded out 1) x) :=
  Flow.block (Flow.next decl tail) (fun _ _ => Fresh.endLocal)

theorem invoke (link : Header.Linked library p) (h : Live m a)
    (room : m.blocks.size + mark.cost a.model x ≤ 2^31)
    {order : List Nat} {stack vs : Stack} {i : Info} {k : Code}
    (given : gather order stack = ([.ptr (loc a.root),.num x],vs))
    (ordinary : Object.Ordinary k) :
    To p (.live (.invoke i mark.name order :: k) stack m)
      (.live k (.unit :: vs) (post m a x)) := by
  have root := h.first.direct
  have dispatch : Callable m shape.name (loc a.root) :=
    ⟨h.rt,root.mostDerived,root.checkCall (.inl rfl),root.recordName⟩
  change m.blocks.size + (if x > 0 then 4 else 2) ≤ 2^31 at room
  have space : m.blocks.size + 2 ≤ 2^31 := by split at room <;> omega
  refine Definition.mutator (d := mutator.link link) (arg := .val argName x)
    rfl rfl (of_decide_eq_true rfl) dispatch (ordinary _ _) space trivial given (beforeEnd m a x)
    ?_ (before_scopes m a x) (finish m a x)
  refine choose (hit := decide (x > 49)) ?_ ?_
  · exact Eval.binary (Library.Method.val h.rt) Eval.lit rfl rfl rfl rfl
  by_cases high : x > 49
  · rw [decide_eq_true high,ite_eq_left (show true = true from rfl),beforeEnd,ite_eq_left high]
    have positive : x > 0 := by omega
    rw [ite_eq_left positive] at room
    have free : (localBody m a x).blocks.size + 2 ≤ 2^31 := by rw [localSize]; omega
    have nz : (localBody m a x).blocks.size ≠ 0 := by rw [localSize]; omega
    refine withFresh (x := x) (Fresh.declare rfl free nz (of_decide_eq_true rfl)
      (arguments m a x) (inputSlot (a := a) (x := x) h.rt)) ?_
    refine Flow.next (renewUpper h ?_) ?_
    · exact (Fresh.project (outerField h.last x) (receiverHere h.last.direct x)
        (of_decide_eq_true rfl)).read (Fresh.slot (outerField h.last x).cell) (by intro eq; cases eq)
    rw [receiveUpper h x]
    refine Flow.one (Fresh.assign (outerField h.staleUpper x) (receiverHere h.staleUpper.direct x)
      (of_decide_eq_true rfl) ?_)
    exact Fresh.read (by rw [localSize]; omega) (outerField h.staleUpper x).cell.runtime
  rw [decide_eq_false high,ite_eq_right Bool.false_ne_true,beforeEnd,ite_eq_right high]
  refine braced (Flow.one ?_)
  refine choose (hit := decide (x > 0)) ?_ ?_
  · exact Eval.binary (insideCall h.rt) Eval.lit rfl rfl rfl rfl
  by_cases positive : x > 0
  · rw [decide_eq_true positive,ite_eq_left (show true = true from rfl),ite_eq_left positive]
    rw [ite_eq_left positive] at room
    have free : (localBody m a x).enter.blocks.size + 2 ≤ 2^31 := by
      change (localBody m a x).blocks.size + 2 ≤ _
      rw [localSize]; omega
    have nz : (localBody m a x).enter.blocks.size ≠ 0 := by
      change (localBody m a x).blocks.size ≠ 0
      rw [localSize]; omega
    have named : (localBody m a x).enter.lookup argName = .ok (.loc ⟨m.blocks.size+1,0⟩) :=
      arguments m a x
    refine withFresh (x := x) (m := (localBody m a x).enter) (out := (localBody (writeNew m a .lo) a x).enter)
      (Fresh.declare rfl free nz (of_decide_eq_true rfl) named (innerSlot (a := a) (x := x) h.rt)) ?_
    refine Flow.next (renewLower h ?_) ?_
    · exact (Fresh.project (innerField h.first x) (receiverHere h.first.direct x).enter
        (of_decide_eq_true rfl)).read (Fresh.slot (innerField h.first x).cell) (by intro eq; cases eq)
    rw [receiveLower h x]
    refine Flow.one (Fresh.assign (innerField h.staleLower x) (receiverHere h.staleLower.direct x).enter
      (of_decide_eq_true rfl) ?_)
    exact Fresh.read (m := (localBody (dropped m (ref a.model.1)) a x).enter) (by
      change (localBody (dropped m (ref a.model.1)) a x).blocks.size ≠ 0
      rw [localSize]; omega) (innerField h.staleLower x).cell.runtime
  rw [decide_eq_false positive,ite_eq_right Bool.false_ne_true,ite_eq_right positive]
  exact Exec.skip

theorem number (fits : Fits x) (position : String) :
    Eval p (.lit ⟨.int,.prvalue,position⟩ x) m (.num x) m := by
  have converted : literal ⟨.int,.prvalue,position⟩ x = .num x := by
    change convert .int x = _
    have z := arithmetic_int fits
    simp [arithmetic] at z
    split at z <;> simp_all
  rw [← converted]
  exact Eval.lit

theorem mutate (link : Header.Linked library p) : Class.IntCall p view mark := by
  constructor
  intro i l id pos arg a n x fit _ room m γ k vs h name size _ _ ordinary
  subst n
  change Live m a at h
  refine Invocation.unary (a := loc a.root) (v := .num x) ?_
    (Object.addressOf (Eval.var name) h.first.direct.address) ?_
  · intro _ _ _ given
    have change := h.afterCall fit
    have after : Live (post m a x) {a with model := mark.update m.blocks.size a.model x} :=
      change.patch.live _ (List.mem_singleton.mpr rfl)
    have update := exchange (γ := γ) h after change.source
      (fun j lt absent => change.patch.idle j lt (fun mem => absent (ledger_mem.mp mem)))
    refine Rule.lift (exit := .value .unit) (out := post m a x)
      (invoke link h room given ordinary) ?_
    iintro H
    imod update $$ H with ⟨W,Y⟩
    imodintro
    iframe W
    isplitl []
    · ipureintro
      exact ⟨rfl,rfl,change.scopes,after.rt,change.patch⟩
    iexact Y
  · exact number fit arg

end Transfer.Dynamic
