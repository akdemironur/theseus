import Theseus.Library.Mini.ClientReuse

/-! Arbitrary non-growing reserve requests after successful relocation.
Each one leaves all budgets and element identities unchanged. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def ending : Code := [.jump .ret,.endCall "main" .int]
def returning : Code := [.jump .ret,.leave,.endCall "main" .int]

variable {c : Views} {g : File} {d : Owners} {q : State} {m : Memory} {ns : List Nat}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {R : Assertion}
  {a : Input} {ptr : Saved} {pos arg : String} {row n : Nat}

theorem reserveSmall (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (cap : q.cap = a.capacity) (small : n ≤ a.capacity)
    (ord : Object.Ordinary k) (room : m.blocks.size+2 ≤ 2^31)
    (next : ∀ out, Frame c g d (some ptr) q out → out.blocks.size = m.blocks.size+2 →
      heap γ out ∗ c.loan γ d q a.funded ∗ R ⊢ wp p (.live k [] out) w Φ) :
    heap γ m ∗ c.loan γ d q a.funded ∗ R ⊢
      wp p (.live (.exec (modify g.vector reserveName pos (lit arg n)) :: k) [] m) w Φ := by
  let call := Expr.call (value .void pos) reserveName [mutable g.vector pos,lit arg n]
  have fit : Fits n := by have := ok.success; unfold limit at this; unfold Fits; omega
  have read : Observation p c d.site q a.funded m call .unit 2 := by
    apply Observation.read
    intro γ mid i k vs step live ordinary enough
    have before := h.observed step live
    exact spec.noGrowth.apply false live (before.receiver ok) (literal fit) fit
      (by omega) ordinary enough
  refine To.wp (t := .live (.eval call :: .drop :: k) [] m) (Segment.one rfl rfl) ?_
  apply read (k := .drop :: k) (.refl _ _) h.valid h.plan ord room
  intro out live _ step
  exact To.wp (Segment.one rfl rfl) (next _ (h.observed step live) step.size)

theorem reserves (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (cap : q.cap = a.capacity)
    (small : ∀ n ∈ ns, n ≤ a.capacity)
    (ord : Object.Ordinary k) (room : m.blocks.size+2*ns.length ≤ 2^31)
    (next : ∀ out, Frame c g d (some ptr) q out → out.blocks.size = m.blocks.size+2*ns.length →
      heap γ out ∗ c.loan γ d q a.funded ∗ R ⊢ wp p (.live k [] out) w Φ) :
    heap γ m ∗ c.loan γ d q a.funded ∗ R ⊢
      wp p (.live ((redundant g row ns).map Instr.exec ++ k) [] m) w Φ := by
  induction ns generalizing m row with
  | nil => exact next m h rfl
  | cons n ns ih =>
    have first := small n (by simp)
    have tail : ∀ y ∈ ns, y ≤ a.capacity := fun y mem => small y (by simp [mem])
    have cmds : Object.Ordinary ((redundant g (row+1) ns).map Instr.exec ++ k) := by
      generalize redundant g (row+1) ns = ss
      clear ih
      induction ss with
      | nil => exact ord
      | cons _ _ same => exact same
    simp only [List.length_cons] at room next
    simp only [redundant,List.map_cons,List.cons_append]
    apply reserveSmall spec ok h cap first cmds (by omega)
    intro mid valid step
    apply ih valid tail (by omega)
    intro out final size
    exact next out final (by omega)

theorem answerRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (contents : q.contents = [a.x,a.y,a.last])
    (room : m.blocks.size+6 ≤ 2^31)
    (next : ∀ out, Frame c g d (some ptr) q out → out.blocks.size = m.blocks.size+6 →
      heap γ out ∗ c.loan γ d q a.funded ∗ R ⊢
        wp p (.live (.leave :: ending) [.num a.answer] out) w Φ) :
    heap γ m ∗ c.loan γ d q a.funded ∗ R ⊢
      wp p (.live [.exec (.ret (some (answer g row))),.leave,.endCall "main" .int] [] m) w Φ := by
  refine To.wp (t := .live (.eval (answer g row) :: returning) [] m) (Segment.one rfl rfl) ?_
  apply Observation.result (k := returning) spec ok (h.names ok).1 contents (.refl _ _) h.valid h.plan
    (fun _ _ => rfl) room
  intro out live _ step
  exact To.wp (Segment.one rfl rfl) (next _ (h.observed step live) step.size)

end Theseus.Library.Mini.Caller
