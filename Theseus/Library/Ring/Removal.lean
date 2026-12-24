import Theseus.Library.Ring.LinkedObservers
import Theseus.Logic.Slice

/-! Open calls for the two ends of pop_front. The first helper
returns a reference into the borrowed range. The default popper
loads the referred integer through the imported xvalue cast. -/

namespace Theseus.Library.Ring
open Logic Logic.Indexed

def frontRefName := "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE6front_Ev"
def popperCallName := "_ZNK6nonstd14ring_span_lite14default_popperIiEclERi"
def dataId := "field:" ++ ringName ++ "/m_data"
def headId := "field:" ++ ringName ++ "/m_front_idx"
def popperId := "overlap:" ++ ringName ++ "/m_popper"

namespace Source

def readData (site : String) : Expr :=
  .cast (info site (.ptr .int)) "LValueToRValue" (field site dataId (.ptr .int))

def frontRef : Expr :=
  .unary (info "859:16" .int .lvalue) "*" false
    (.binary (info "859:19" (.ptr .int)) "+" (readData "859:19") (read "859:28" headId))

def popperReturn : Expr :=
  .cast (info "409:16" .int) "LValueToRValue"
    (.cast (info "409:16" .int .xvalue) "NoOp" (.var (info "409:29" .int .lvalue) "d0"))

def popperCall : Func :=
  ⟨popperCallName,[⟨"this",.ptr (.record popperName),false⟩,⟨"d0",.int,true⟩],
   .int,.seq [.block [.ret (some popperReturn)]],false⟩

variable {p : Program} (link : Header.Linked library p)
include link

theorem frontRef_def : p.funcs.find? (·.name == frontRefName) =
    some (observer frontRefName .int frontRef) := link.function rfl
theorem popperCall_def : p.funcs.find? (·.name == popperCallName) =
    some popperCall := link.function rfl

end Source

variable {p : Program} {m : Memory} {a d base : Addr} {b c : Block} {g head n : Nat} {x : Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

def Data (m : Memory) (b : Block) (base : Addr) : Prop :=
  ∃ f d c g, b.fields.find? (·.id == dataId) = some f ∧ f.binding = some d ∧
    Slot m d c g (.ptr .int) .live (.ptr base)

theorem Receiver.readData (h : Receiver m a b ringName) (data : Data m b base) (site : String) :
    Eval p (Source.readData site) (localMem a m) (.ptr base) (localMem a m) := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := data
  exact eval_read (h.field (arg := .none) trivial hf hd site (.ptr .int))
    (Method.slot slot) (by intro e; cases e)

theorem bodyRange {arg : Method.Arg} (r : Range m base n) :
    Range (Method.body ringName a arg m) base n := by
  obtain ⟨c,hc,t,el,hi⟩ := r.allocated
  exact ⟨r.nz,⟨c,(Method.prior (Array.getElem?_eq_some_iff.mp hc).choose).trans hc,t,el,hi⟩,
    Method.runtime r.runtime⟩

theorem front_ref (link : Header.Linked library p) (h : Receiver m a b ringName)
    (data : Data m b base) (index : Word m b headId head)
    (range : Range m base n) (bound : head < n)
    (cell : Slot m (advance base head) c g .int .live (.num x)) :
    Observation p m a frontRefName (.loc (advance base head)) := by
  refine observe h rfl (Source.frontRef_def link) ?_
  let mid := localMem a m
  have r : Range mid base n := bodyRange range
  have el : c.elements = none := by
    obtain ⟨_,present,_,el,_⟩ := range.allocated
    cases Option.some.inj (Option.some.inj (cell.present.symm.trans present))
    exact el
  have selected : Slot mid (advance base head) c g .int .live (.num x) := Method.slot cell
  have des : mid.designate (.ptr (advance base head)) = .ok (.loc (advance base head)) := by
    simp [Memory.designate,selected.element,cell.ty,Memory.deref,el,Bind.bind,Except.bind]
    rfl
  have ok : binaryOp mid (.ptr .int) "+" (.ptr base) (.num head) =
      .ok (mid,.ptr (advance base head)) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,r.offset (Nat.le_of_lt bound),
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Eval.dereference (Eval.both (fun _ _ => rfl)
    (h.readData data "859:19") (h.read index "859:28") ?_ ?_) des
  · intro k vs
    change [applyBinary (Source.info "859:19" (.ptr .int)) "+" false k
      (.num head :: .ptr base :: vs) mid] = _
    simp [applyBinary,operands,Source.info,ok]
    rfl
  · intro k vs
    change [applyBinary (Source.info "859:19" (.ptr .int)) "+" true k
      (.ptr base :: .num head :: vs) mid] = _
    simp [applyBinary,operands,Source.info,ok]
    rfl

theorem default_pop (link : Header.Linked library p) (h : Receiver m a b popperName)
    (cell : Slot m d c g .int .live (.num x))
    (hd : gather order stack = ([.ptr a,.loc d],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popperCallName order :: k) stack m)
      (.live k (.num x :: vs) (Method.padded m 1)) := by
  let arg := Method.Arg.ref "d0" d
  refine (Method.enter (arg := arg) (cls := popperName) (result := .int)
    (code := .seq [.block [.ret (some Source.popperReturn)]]) rfl
    (Source.popperCall_def link) phase h.runtime space ⟨c,cell.element⟩
    h.mostDerived h.checkCall h.recordName hd).trans ?_
  let mid := Method.body popperName a arg m
  have read : Eval p Source.popperReturn mid (.num x) mid := by
    exact eval_read (Eval.cast (Eval.var Method.ref) (by decide) rfl)
      (Method.slot cell) (by intro e; cases e)
  refine Arguments.seq.trans (Arguments.block.trans ((Arguments.ret read).trans ?_))
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num x :: vs) (Method.frame popperName a arg m))
    rfl rfl ?_
  exact Method.leave

end Theseus.Library.Ring
