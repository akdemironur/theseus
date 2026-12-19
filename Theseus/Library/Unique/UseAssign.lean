import Theseus.Library.Unique.UseMove

/-! Assigning from a second live owner or from the destination itself.
The self case needs only one permission and preserves the asset. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m out : Memory} {xs : List Item}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h r : Holding} {Q : Ensures}
  {s d : Site} {f : File} {row : Nat} {P : Assertion} {e : Expr} {v : Value}

theorem discard (call : Rule γ p (.live (.eval e :: .drop :: k) [] m) m P (.drop :: k) [] Q)
    (pre : V.items γ xs ⊢ P)
    (next : ∀ exit out word, iprop(heap γ out ∗ Q exit out word ⊢
      wp p (resume (.drop :: k) [] exit out) word post)) :
    Goal p V γ m xs (.exec (.eval e) :: k) post := by
  have start : To p (.live (.exec (.eval e) :: k) [] m) (.live (.eval e :: .drop :: k) [] m) :=
    Segment.one rfl rfl
  apply start.wp
  refine BIBase.Entails.trans ?_ (call.use (by simpa only [List.nil_append] using next))
  iintro ⟨W,H⟩
  ihave H := pre $$ H
  iframe

theorem dropped : To p (.live (.drop :: k) [v] out) (.live k [] out) := Segment.one rfl rfl

theorem Context.assign (c : Context V rest m [⟨d,r⟩,⟨s,h⟩]) (dst : V.valid out s r)
    (src : V.valid out d none)
    (step : Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h)) :
    Context V rest out [⟨d,none⟩,⟨s,r⟩] := by
  have left : V.valid m s h := c.live _ (.tail _ (.head _))
  have right : V.valid m d r := c.live _ (.head _)
  have flow := step.flow left.2 ((V.member left.1).union (V.member right.1))
    ((V.member dst.1).union (V.member src.1))
  refine c.post step flow (by simpa [View.liveItems] using And.intro src dst) rfl ?_
  intro j old ne
  simp only [owns_cons,Item.owns] at old ⊢
  rcases old with (w|w)|(w|w)|w
  · exact .inl (.inl w)
  · exact .inr (.inl (.inr w))
  · exact .inr (.inl (.inl w))
  · exact (ne w).elim
  · exact .inr (.inr w)

theorem assign (spec : Spec p V) (c : Context V rest m [⟨d,r⟩,⟨s,h⟩]) (ne : s.id ≠ d.id)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 5 ≤ 2^31)
    (next : ∀ out : Memory, Context V rest out [⟨d,none⟩,⟨s,r⟩] → out.blocks.size = m.blocks.size + 5 →
      Goal p V γ out [⟨d,none⟩,⟨s,r⟩] k post) :
    Goal p V γ m [⟨d,r⟩,⟨s,h⟩] (.exec (f.assign row s.id d.id) :: k) post := by
  have dst : V.valid m s h := c.live _ (.tail _ (.head _))
  have src : V.valid m d r := c.live _ (.head _)
  have recv := V.receiver (p := p) (pos := f.atPos row 7) (u := info ty (f.atPos row 5) .lvalue)
    dst.1 (lookup c (by simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr ne]))
  have rhs := eval_ref (p := p) (d := d) (pos := f.atPos row 9) (arg := f.atPos row 34)
    (lookup c (by simp [lexical]))
  have rule := (spec.assign γ m s d h r (.drop :: k) [] (fun _ _ => ordinary _ _) dst src room).unary
    (i := info ty (f.atPos row 5) .lvalue) recv rhs
  refine discard rule ?_ ?_
  · simp only [View.items]
    iintro ⟨D,H,-⟩; iframe
  intro exit out word
  unfold movedTo
  iintro ⟨W,%facts,H,D⟩
  obtain ⟨rfl,rfl,dst',src',step⟩ := facts
  have tail := next out (c.assign dst' src' step) step.size
  simp only [Goal,View.items] at tail
  simp only [resume]
  iapply dropped.wp tail
  iframe

theorem self (spec : Spec p V) (c : Context V rest m [⟨d,r⟩,⟨s,h⟩]) (ne : s.id ≠ d.id)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out : Memory, Context V rest out [⟨d,r⟩,⟨s,h⟩] → out.blocks.size = m.blocks.size + 1 →
      Goal p V γ out [⟨d,r⟩,⟨s,h⟩] k post) :
    Goal p V γ m [⟨d,r⟩,⟨s,h⟩] (.exec (f.assign row s.id s.id) :: k) post := by
  have valid : V.valid m s h := c.live _ (.tail _ (.head _))
  have bound := lookup (d := s) c (by simp [lexical,List.lookup,beq_eq_false_iff_ne.mpr ne])
  have rule := (spec.self γ m s h (.drop :: k) [] (fun _ _ => ordinary _ _) valid room).unary
    (i := info ty (f.atPos row 5) .lvalue)
    (V.receiver (pos := f.atPos row 7) (u := info ty (f.atPos row 5) .lvalue) valid.1 bound)
    (eval_ref (pos := f.atPos row 9) (arg := f.atPos row 34) bound)
  refine discard (rule.frame (V.own γ d r)) ?_ ?_
  · simp only [View.items]
    iintro ⟨D,H,-⟩; iframe
  intro exit out word
  unfold unchanged
  iintro ⟨W,⟨%facts,H⟩,D⟩
  obtain ⟨rfl,rfl,_,step⟩ := facts
  have tail := next out (c.read step) step.size
  simp only [Goal,View.items] at tail
  simp only [resume]
  iapply dropped.wp tail
  iframe

end Theseus.Library.Unique.Caller
