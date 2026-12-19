import Theseus.Library.Search.Cost
import Theseus.Library.Padding
import Theseus.Library.Search.Window
import Theseus.Applications.Seek.Sites
import Theseus.Framework.CostedWhile
import Theseus.Framework.Projection

/-! Common pure operands for the two search bodies, including
array-to-pointer decay, endpoints and the final pointer difference. -/
namespace Theseus.Applications.Seek
open Library Library.Search
open Logic Logic.Iter Logic.Indexed CoreLife

structure Bound {d : Template} (w : Window d) (n : Names) (m : Memory) : Prop where
  values : m.lookup n.values = .ok (.loc w.base)
  range : m.lookup n.range = .ok (.loc w.range)

variable [labels : Labels]
variable {d : Template} {w : Window d} {p : Program} {m : Memory} {n : Names}
  {t : Ty} {id : String} {b : Block} {i : Nat} {x : Int} {mode : Mode} {extra : Nat}

omit labels in
theorem Bound.pad (h : Bound w n m) : Bound w n (Method.padded m extra) := ⟨h.values,h.range⟩

theorem Bound.decay (h : Bound w n m) (inputs : Inputs w m) (pos : String) :
    Eval p (Marked.decay d n pos) m (.ptr w.base) m :=
  Eval.cast (Eval.var h.values) (by decide) inputs.address

theorem Bound.read (h : Bound w n m) (obj : Method.Direct m w.range b d.rangeName)
    (member : MemberAt m b id t x) (pos : String) :
    Eval p (Marked.readField d n pos t id) m (.num x) m := by
  obtain ⟨_,_,_,_,f,binding,slot⟩ := member
  exact eval_read (Eval.member (Eval.var h.range) (obj.member f binding)) slot (by intro eq; cases eq)

theorem Bound.key (h : Bound w n m) (inputs : Inputs w m) (pos : String) :
    Eval p (Marked.readField d n pos d.elem d.keyField) m (.num w.key) m := by
  obtain ⟨_,obj,_,_,_,key⟩ := inputs.record
  exact h.read obj key pos

theorem Bound.offset (h : Bound w n m) (inputs : Inputs w m)
    (obj : Method.Direct m w.range b d.rangeName) (field : MemberAt m b id .uint i)
    (le : i ≤ w.owner.size) (pos fromPos : String) :
    Eval p (Marked.endpoint d n pos fromPos id) m (.ptr (w.owner.addr i)) m := by
  have off : m.offset (.ptr w.base) i = .ok (.ptr (w.owner.addr i)) := by
    simpa [Window.base] using inputs.data.offset (i := 0) (j := i) (by omega)
  have compute : binaryOp m d.ptr "+" (.ptr w.base) (.num i) =
      .ok (m,.ptr (w.owner.addr i)) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,off,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Eval.cast (v := .ptr (w.owner.addr i)) ?_ (by decide) rfl
  refine Eval.both (fun _ _ => rfl) (h.decay inputs pos) (h.read obj field fromPos) ?_ ?_
  · intro k vs
    change [applyBinary (Marked.info pos d.ptr) "+" false k (.num i :: .ptr w.base :: vs) m] = _
    simp [applyBinary,operands,compute,Marked.info,Source.info,Framework.Sites.mark]
  · intro k vs
    change [applyBinary (Marked.info pos d.ptr) "+" true k (.ptr w.base :: .num i :: vs) m] = _
    simp [applyBinary,operands,compute,Marked.info,Source.info,Framework.Sites.mark]

theorem Bound.first (h : Bound w n m) (inputs : Inputs w m) (pos fromPos : String) :
    Eval p (Marked.endpoint d n pos fromPos d.firstField) m (.ptr (w.owner.addr w.first)) m := by
  obtain ⟨_,obj,_,first,_,_⟩ := inputs.record
  exact h.offset inputs obj first (Nat.le_trans w.bounds.1 w.bounds.2) pos fromPos

theorem Bound.last (h : Bound w n m) (inputs : Inputs w m) (pos fromPos : String) :
    Eval p (Marked.endpoint d n pos fromPos d.lastField) m (.ptr (w.owner.addr w.last)) m := by
  obtain ⟨_,obj,_,_,last,_⟩ := inputs.record
  exact h.offset inputs obj last w.bounds.2 pos fromPos

omit labels in
theorem convert_uint (lt : i < 2^32) : convert .uint i = .num i := by
  change Value.num ((i : Int) % (2^32)) = _
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private theorem distance {lhs : Expr} {pos base result : String}
    (h : Bound w n m) (inputs : Inputs w m) (le : i ≤ w.owner.size)
    (read : Eval p lhs m (.ptr (w.owner.addr i)) m)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary (Marked.info pos .long) "-"
        lhs (Marked.decay d n base)) :: k) vs m) =
      [.live (.eval lhs :: .eval (Marked.decay d n base) ::
          .binary (Marked.info pos .long) "-" false :: k) vs m,
       .live (.eval (Marked.decay d n base) :: .eval lhs ::
          .binary (Marked.info pos .long) "-" true :: k) vs m]) :
    Eval p (.cast (Marked.info result .uint) "NoOp" (.cast (Marked.info pos .uint) "IntegralCast"
      (.binary (Marked.info pos .long) "-" lhs (Marked.decay d n base)))) m (.num i) m := by
  have diff : m.diff (.ptr (w.owner.addr i)) (.ptr w.base) = .ok i := inputs.data.distance le
  have value : binaryOp m Ty.long "-" (.ptr (w.owner.addr i)) (.ptr w.base) =
      .ok (m,.num i) := by
    simp [binaryOp,show isAssign "-" = false by rfl,binaryValue,diff,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Eval.cast (v := .num i) (Eval.cast (v := .num i) ?_ (by decide) ?_) (by decide) rfl
  · exact Eval.pointer_compare plan read (h.decay inputs base)
      (inputs.data.fixed (i := i) (j := 0)) (inputs.data.fixed (i := 0) (j := i)) value
  · change Except.ok (convert .uint i) = _
    rw [convert_uint (Nat.lt_of_le_of_lt le (w.capacity.symm ▸ w.small))]

def resultPtr (d : Template) (n : Names) : Mode → Expr
  | .raw => cpp_select% (Framework.Part.descend (Marked.resultExpr d n .raw) [0,0,0])
  | .object => cpp_select% (Framework.Part.descend (Marked.resultExpr d n .object) [0,0,0])

theorem Bound.result (h : Bound w n m) (inputs : Inputs w m) (le : i ≤ w.owner.size)
    (read : Eval p (resultPtr d n mode) m (.ptr (w.owner.addr i)) m) :
    Eval p (Marked.resultExpr d n mode) m (.num i) m := by
  cases mode <;> exact distance h inputs le read (fun _ _ => rfl)

variable {d : Template} {w : Window d} {p : Program} {m out : Memory} {n : Names}
  {i : Nat} {x y : Int} {xs : List Int} {mode : Mode} {extra : Nat}
  {info : Info} {l r : Expr} {a : Addr} {b : Block} {g : Nat} {t : Ty}

omit labels in
theorem padInputs (h : Inputs w m) : Inputs w (Method.padded m extra) :=
  h.transport (fun _ lt => Object.holes_at lt extra) h.data.runtime

omit labels in
theorem padSuffix (h : Suffix w m i xs) : Suffix w (Method.padded m extra) i xs :=
  h.transport (fun _ lt => Object.holes_at lt extra) h.data.runtime

theorem mismatch (h : Suffix w m i (x::xs)) (bound : Bound w n m)
    (current : OrdinaryEval p (Marked.current d n mode) m (.loc (w.owner.addr i))
      (Method.padded m (mode.extra 1))) :
    OrdinaryEval p (Marked.mismatch d n mode) m (boolean (x != w.key)) (Method.padded m (mode.extra 1)) := by
  obtain ⟨_,slot⟩ := h.head
  refine Framework.Guard.unequal (current.load (Method.slot_pad slot) (by intro bad; cases bad)) (bound.key h.toInputs _)
    (bound.pad.key (padInputs h.toInputs) _) rfl ?_
  intro term form
  cases form with
  | cast _ _ inside => cases inside

end Theseus.Applications.Seek
