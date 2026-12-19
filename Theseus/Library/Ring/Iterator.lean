import Theseus.Library.Ring.At

/-! The imported non-const iterator uses an unsigned logical position
and a pointer back to its ring. These premises retain their distinct
member identities and storage generations. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

def indexId := "field:" ++ iteratorName ++ "/m_idx"
def parentId := "field:" ++ iteratorName ++ "/m_rs"

def derefName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEdeEv"

structure IteratorSite where
  loc : Addr
  index : Addr
  parent : Addr
  indexGen : Nat
  parentGen : Nat

structure Cursor (it : IteratorSite) (m : Memory) (a : Addr) (j : Nat)
    (b c : Block) : Prop where
  receiver : Receiver m it.loc b iteratorName
  direct : b.arraySite = none
  index : Counts.binding b indexId it.index
  parent : Counts.binding b parentId it.parent
  position : Slot m it.index c it.indexGen .ulong .live (.num j)
  target : ∃ d, Slot m it.parent d it.parentGen (.ptr (.record ringName)) .live (.ptr a)

namespace Source

def iteratorSelf (star read : String) : Expr :=
  .unary (info star (.record iteratorName) .lvalue) "*" false
    (readVar read "this" (.ptr (.record iteratorName)))

def iteratorField (site id : String) (ty : Ty) : Expr :=
  .member (info site ty .lvalue) (iteratorSelf site site) id

def iteratorRead (site id : String) (ty : Ty) : Expr :=
  .cast (info site ty) "LValueToRValue" (iteratorField site id ty)

def parentAddress : Expr :=
  .unary (info "975:16" (.ptr (.record ringName))) "&" false
    (.unary (info "975:16" (.record ringName) .lvalue) "*" false
      (iteratorRead "975:16" parentId (.ptr (.record ringName))))

def deref : Expr :=
  .call (info "975:16" .int .lvalue) atName
    [parentAddress,iteratorRead "975:27" indexId .ulong]

def iteratorMethod (fn : String) (arg : Method.Arg) (result : Ty) (body : List Stmt) : Func :=
  ⟨fn,⟨"this",.ptr (.record iteratorName),false⟩ :: arg.params,result,.seq [.block body],true⟩

theorem deref_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == derefName) =
      some (iteratorMethod derefName .none .int [.ret (some deref)]) := link.function rfl

end Source

variable {p : Program} {m : Memory} {a : Addr} {b c : Block} {it : IteratorSite}
  {j : Nat} {d : Addr} {arg : Method.Arg} {id : String}

abbrev iteratorBody (it : IteratorSite) (arg : Method.Arg) (m : Memory) :=
  Method.body iteratorName it.loc arg m

theorem iteratorSelf (h : Receiver m it.loc b iteratorName) (distinct : arg.distinct)
    (star read : String) :
    let mid := iteratorBody it arg m
    Eval p (Source.iteratorSelf star read) mid (.loc it.loc) mid := by
  have bound := (Array.getElem?_eq_some_iff.mp h.present).choose
  exact Eval.dereference (Method.readThis (count := 0) distinct (by omega) h.runtime)
    h.inside.designate

theorem iteratorField (h : Receiver m it.loc b iteratorName) (distinct : arg.distinct)
    (binding : Counts.binding b id d) (site : String) (ty : Ty) :
    let mid := iteratorBody it arg m
    Eval p (Source.iteratorField site id ty) mid (.loc d) mid := by
  obtain ⟨f,found,atField⟩ := binding
  apply Eval.member (iteratorSelf h distinct site site)
  simp [Memory.member,h.inside.recordAt,found,atField,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Cursor.readPosition (h : Cursor it m a j b c) (distinct : arg.distinct) (site : String) :
    let mid := iteratorBody it arg m
    Eval p (Source.iteratorRead site indexId .ulong) mid (.num j) mid :=
  eval_read (iteratorField h.receiver distinct h.index site .ulong) (Method.slot h.position)
    (by intro e; cases e)

theorem Cursor.readParent (h : Cursor it m a j b c) (distinct : arg.distinct) (site : String) :
    let mid := iteratorBody it arg m
    Eval p (Source.iteratorRead site parentId (.ptr (.record ringName))) mid (.ptr a) mid := by
  obtain ⟨_,cell⟩ := h.target
  exact eval_read (iteratorField h.receiver distinct h.parent site _) (Method.slot cell)
    (by intro e; cases e)

theorem Cursor.inside {cls : String} {atObj : Addr} {other : Method.Arg} (h : Cursor it m a j b c) :
    Cursor it (Method.body cls atObj other m) a j b c := by
  obtain ⟨_,cell⟩ := h.target
  exact ⟨{h.receiver with
    present := (Method.prior (Array.getElem?_eq_some_iff.mp h.receiver.present).choose).trans
      h.receiver.present
    runtime := Method.runtime h.receiver.runtime},h.direct,h.index,h.parent,Method.slot h.position,
    _,Method.slot cell⟩

theorem Readable.inIterator {s : Site} {q : Buffer Int} (h : Readable s m q b) :
    Readable s (iteratorBody it arg m) q b :=
  h.transport (fun _ lt => Method.prior (cls := iteratorName) (a := it.loc) (arg := arg) lt)
    (Method.runtime h.receiver.runtime)

end Theseus.Library.Ring
