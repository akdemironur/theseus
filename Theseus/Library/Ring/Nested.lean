import Theseus.Library.Padding
import Theseus.Library.Ring.Normalize
import Theseus.Library.Ring.Increment

/-! Receiver and effect rules for nested calls. In the direct
overloads a non-const receiver invokes a const observer through
the imported qualification conversion. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def Source.constAddress (site : String) : Expr :=
  .unary (info site (.ptr (.record ringName))) "&" false
    (.unary (info site (.record ringName) .lvalue) "*" false
      (.cast (info site (.ptr (.record ringName))) "NoOp"
        (readVar site "this" (.ptr (.record ringName)))))

abbrev nested (a : Addr) (arg : Method.Arg) (m : Memory) (n : Nat) :=
  Method.padded (Method.body ringName a arg m) n

variable {m out : Memory} {a d : Addr} {p : Program} {b c : Block} {n g cap : Nat}
  {arg : Method.Arg} {id fn : String} {k : Code} {vs : Stack} {i : Info} {w : Logic.Word}

theorem Stable.pad : Stable m (Method.padded m n) :=
  ⟨fun _ => rfl,fun _ h => Object.holes_at h n,id⟩

theorem Receiver.afterWord {cls : String} (h : Receiver m a b cls) {v : Value}
    (slot : Slot m d c g .ulong .live v) (x : Value) : Receiver (put m d c x) a b cls := by
  have ne : d.block ≠ a.block := by
    intro eq
    have hit := slot.present
    rw [eq,h.present] at hit
    cases Option.some.inj (Option.some.inj hit)
    have ty := slot.ty
    rw [h.ty] at ty
    cases ty
  exact {h with present := by simp [put,ne,h.present]}

theorem word_body {v : Nat} (h : Word m b id v) : Word (nested a arg m n) b id v := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := h
  exact ⟨f,d,c,g,hf,hd,Method.slot_pad (Method.slot slot)⟩

theorem Receiver.insideAt (h : Receiver m a b ringName) :
    Receiver (nested a arg m n) a b ringName :=
  Stable.pad.keep h.inside

theorem Receiver.selfAt (h : Receiver m a b ringName) (distinct : arg.distinct)
    (site : String) :
    let mid := nested a arg m n
    Eval p (Source.readVar site "this" (.ptr (.record ringName))) mid (.ptr a) mid := by
  have bound := (Array.getElem?_eq_some_iff.mp h.present).choose
  exact Method.readThis distinct (by omega) h.runtime

theorem Receiver.constAddress (h : Receiver m a b ringName) (direct : b.arraySite = none)
    (distinct : arg.distinct) (site : String) :
    let mid := nested a arg m n
    Eval p (Source.constAddress site) mid (.ptr a) mid := by
  have r := h.insideAt (arg := arg) (n := n)
  apply Object.addressOf (Eval.dereference (Eval.cast (h.selfAt distinct site) (by decide) rfl)
    r.designate)
  simp [Memory.address,r.element,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Receiver.fieldAt {f : Member} (h : Receiver m a b ringName)
    (distinct : arg.distinct) (found : b.fields.find? (·.id == id) = some f)
    (binding : f.binding = some d) (site : String) (ty : Ty) :
    let mid := nested a arg m n
    Eval p (Source.field site id ty) mid (.loc d) mid := by
  have r := h.insideAt (arg := arg) (n := n)
  apply Eval.member (Eval.dereference (h.selfAt distinct site) r.designate)
  simp [Memory.member,r.recordAt,found,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Receiver.readAt {v : Nat} (h : Receiver m a b ringName)
    (distinct : arg.distinct) (field : Word m b id v) (site : String) :
    let mid := nested a arg m n
    Eval p (Source.read site id) mid (.num v) mid := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := field
  exact eval_read (h.fieldAt distinct hf hd site .ulong)
    (Method.slot_pad (Method.slot slot)) (by intro e; cases e)

theorem normalize_expr {self index : Expr} {x : Nat}
    (link : Header.Linked library p) (h : Receiver m a b ringName) (direct : b.arraySite = none)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (receiver : Eval p self m (.ptr a) m) (value : Eval p index m (.num x) m)
    (phase : Object.Ordinary k) (space : m.blocks.size+7 ≤ 2^31) :
    Segment p (.live (.eval (.call i normalizeName [self,index]) :: k) vs m)
      (.live k (.num (x % cap : Nat) :: vs) (Method.padded m 7))
      (Tag.events (normBody m a x)) := by
  refine Arguments.call2 (C := fun s => Segment p s
      (.live k (.num (x % cap : Nat) :: vs) (Method.padded m 7)) (Tag.events (normBody m a x)))
    (fun _ _ step rest => step.trans rest) ?_ receiver value ?_
  · exact Segment.next (w := []) (v := Tag.events (normBody m a x)) (fun _ _ => rfl)
  · intro order args hd
    exact normalize link h direct capacity pos hd phase space

theorem assign_stmt {lhs rhs : Expr} {v old : Value} {ty : Ty}
    (right : Segment p (.live (.eval rhs :: .eval lhs :: .binary i "=" true :: .drop :: k) vs m)
      (.live (.eval lhs :: .binary i "=" true :: .drop :: k) (v :: vs) out) w)
    (left : Eval p lhs out (.loc d) out) (slot : Slot out d c g ty .live old) :
    Segment p (.live (.exec (.eval (.binary i "=" lhs rhs)) :: k) vs m)
      (.live k vs (put out d c v)) w := by
  refine Segment.lead (u := .live (.eval (.binary i "=" lhs rhs) :: .drop :: k) vs m) rfl rfl ?_
  refine Segment.lead (u := .live (.eval rhs :: .eval lhs :: .binary i "=" true :: .drop :: k)
    vs m) rfl rfl (right.follow ?_)
  refine (left _ _).trans ?_
  refine To.step (u := .live (.drop :: k) (.loc d :: vs) (put out d c v)) ?_ rfl
    (Segment.one rfl rfl)
  change [applyBinary i "=" true (.drop :: k) (.loc d :: v :: vs) out] = _
  have ok : binaryOp out i.ty "=" (.loc d) v = .ok (put out d c v,.loc d) := by
    simp [binaryOp,show isAssign "=" = true by rfl,slot.modifiable,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem finishPaddedAction (cost : arg.cost = 1) (notMain : fn ≠ "main") :
    To p (.live (exitCode fn .void k) vs (nested a arg m n))
      (.live k (.unit :: vs) (Method.padded m (n+1))) := by
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.padded (Method.frame ringName a arg m) n)) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs
      (Method.padded (Method.frame ringName a arg m) n)] = _
    simp [fallthrough,notMain]
    rfl
  exact (Method.leave_padded cost n).trans (Segment.one rfl rfl)

end Theseus.Library.Ring
