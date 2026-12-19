import Theseus.Library.Ring.Modulo
import Theseus.Library.Ring.TagConstruct
import Theseus.Library.Ring.TagCleanup

/-! The one-argument wrapper calls the modulo overload in every
permitted argument order. Its cost includes the receiver and index
of both calls, both temporaries, and the base subobject. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def normalizeName :=
  "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE10normalize_Em"

namespace Source

def address (site : String) : Expr :=
  .unary (info site (.ptr (.record ringName))) "&" false
    (.unary (info site (.record ringName) .lvalue) "*" false
      (readVar site "this" (.ptr (.record ringName))))

def moduloCall : Expr :=
  .call (info "838:16" .ulong) moduloName
    [address "838:16",readVar "838:28" "d14" .ulong,Tag.expression]

def normalize : Expr := .cleanup (info "838:16" .ulong) moduloCall

theorem normalize_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == normalizeName) =
      some ⟨normalizeName,IndexFrame.params "d14" none,.ulong,
        .seq [.block [.ret (some normalize)]],true⟩ := link.function rfl

end Source

/-- The temporary expression adds no names and writes no old blocks. -/
structure Stable (m out : Memory) : Prop where
  lookup : ∀ id, out.lookup id = m.lookup id
  prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?
  runtime : m.constantFloor = none → out.constantFloor = none

variable {m out : Memory} {p : Program} {a : Addr} {b : Block} {cap n : Nat}

theorem Stable.enter : Stable m m.enter := ⟨fun _ => rfl,fun _ _ => rfl,id⟩

theorem Stable.ready : Stable m (Tag.ready m) := by
  refine ⟨fun _ => rfl,?_,id⟩
  intro j lt
  simp only [Tag.ready,Tag.pair,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem Stable.keep (step : Stable m out) (h : Receiver m a b ringName) :
    Receiver out a b ringName :=
  {h with
    present := (step.prior _ (Array.getElem?_eq_some_iff.mp h.present).choose).trans h.present
    runtime := step.runtime h.runtime}

theorem Stable.slot {d : Addr} {c : Block} {g : Nat} {ty : Ty} {v : Value}
    (step : Stable m out) (h : Slot m d c g ty .live v) :
    Slot out d c g ty .live v :=
  h.transport (step.prior _ (Array.getElem?_eq_some_iff.mp h.present).choose)
    (step.runtime h.runtime)

theorem Stable.word {id : String} (step : Stable m out) (h : Word m b id n) : Word out b id n := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := h
  exact ⟨f,d,c,g,hf,hd,step.slot slot⟩

theorem Receiver.address (h : Receiver m a b ringName) (direct : b.arraySite = none)
    (site : String) (arg : Eval p (Source.readVar site "this" (.ptr (.record ringName)))
      m (.ptr a) m) : Eval p (Source.address site) m (.ptr a) m := by
  apply Object.addressOf (Eval.dereference arg h.designate)
  simp [Memory.address,h.element,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

abbrev normBody (m : Memory) (a : Addr) (n : Nat) :=
  IndexFrame.body m a "d14" n none

theorem normalize_events :
    Tag.events (normBody m a n) = [.adopted ⟨⟨m.blocks.size+3,0⟩,0,""⟩] := by
  simp [Tag.events,Tag.base,normBody,IndexFrame.frame,Memory.enter]

private theorem normThis (step : Stable (normBody m a n) out) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) : Eval p (Source.address "838:16") out (.ptr a) out := by
  refine (step.keep (IndexFrame.inside h)).address direct _ ?_
  let d : Addr := ⟨m.blocks.size,0⟩
  have name : out.lookup "this" = .ok (.loc d) := by rw [step.lookup]; rfl
  have bound := (Array.getElem?_eq_some_iff.mp h.present).choose
  have cell : Slot (normBody m a n) d (Method.self ringName a) 0
      (.ptr (.record ringName)) .live (.ptr a) :=
    ⟨by change m.blocks.size ≠ 0; omega, by
      simp [d,normBody,IndexFrame.body,IndexFrame.frame,Memory.enter,Array.getElem?_push],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,IndexFrame.runtime h.runtime⟩
  exact eval_read (Eval.var name) (step.slot cell) (by intro eq; cases eq)

private theorem normIndex (step : Stable (normBody m a n) out) (h : Receiver m a b ringName) :
    Eval p (Source.readVar "838:28" "d14" .ulong) out (.num n) out := by
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have name : out.lookup "d14" = .ok (.loc d) := by rw [step.lookup]; rfl
  have cell : Slot (normBody m a n) d (Method.param .ulong (.num n)) 0 .ulong .live (.num n) :=
    ⟨by simp [d], by simp only [d,normBody,IndexFrame.body,IndexFrame.frame,Memory.enter,
        Array.getElem?_push,Array.size_push,↓reduceIte],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,IndexFrame.runtime h.runtime⟩
  exact eval_read (Eval.var name) (step.slot cell) (by intro eq; cases eq)

variable {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

theorem normalize_call (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (field : Word m b capacityId cap) (pos : 0 < cap)
    (phase : Object.Ordinary k) (space : m.blocks.size + 7 ≤ 2^31) :
    let mid := normBody m a n
    Segment p (.live (.eval Source.normalize :: k) vs mid)
      (.live k (.num (n % cap : Nat) :: vs) (Method.padded mid 5)) (Tag.events mid) := by
  intro mid
  have size : mid.blocks.size = m.blocks.size + 2 := by
    simp [mid,IndexFrame.frame,Memory.enter]
  have nz : mid.blocks.size ≠ 0 := by omega
  have limit : (Tag.ready mid).blocks.size = mid.blocks.size + 3 := by simp [Tag.ready,Tag.pair]
  have same : Stable mid (Tag.ready mid) := Stable.ready
  have inside : Receiver mid a b ringName := IndexFrame.inside h
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := field
  have count : Word mid b capacityId cap :=
    ⟨f,d,c,g,hf,hd,slot.transport (IndexFrame.prior (a := a) (n := n) (tag := none)
        (id := "d14") (Array.getElem?_eq_some_iff.mp slot.present).choose) inside.runtime⟩
  refine Segment.lead (u := .live (.eval Source.moduloCall :: .leave :: k) vs mid.enter) rfl rfl ?_
  refine Segment.follow (u := .live (.leave :: k) (.num (n % cap : Nat) :: vs)
    (Method.padded (Tag.ready mid) 2)) ?_ (Tag.leave nz)
  refine Arguments.call3_last (y := .num n) (normThis Stable.enter h direct)
    (normIndex Stable.enter h) (normThis same h direct) (normIndex same h)
    (fun site => Tag.construct link nz (by omega) site) ?_
  intro order stack hd
  exact modulo link (same.keep inside) (same.word count) pos ⟨_,Tag.present⟩ hd
    (fun m v => phase m v) (by omega)

theorem normalize (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (field : Word m b capacityId cap) (pos : 0 < cap)
    (hd : gather order stack = ([.ptr a,.num n],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 7 ≤ 2^31) :
    Segment p (.live (.invoke i normalizeName order :: k) stack m)
      (.live k (.num (n % cap : Nat) :: vs) (Method.padded m 7))
      (Tag.events (normBody m a n)) :=
  IndexFrame.invoke_eval (cost := 5) (n := n) rfl (Source.normalize_def link) h trivial hd phase
    (by omega) (normalize_call link h direct field pos (fun m v => phase m v) space)

end Theseus.Library.Ring
