import Theseus.Library.Unique.Use

namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m : Memory} {xs : List Item}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h : Holding}
  {d : Site} {f : File} {row col : Nat} {id pos arg : String}

theorem lookup (c : Context V rest m xs)
    (found : (lexical xs).names.lookup d.id = some d.loc) :
    m.lookup d.id = .ok (.loc d.loc) := by
  simp [Memory.lookup,c.scopes,found]
  rfl

theorem eval_ref (bound : m.lookup d.id = .ok (.loc d.loc)) :
    Eval p (ref pos arg d.id) m (.loc d.loc) m :=
  Eval.cast (Eval.var bound) (by decide) rfl

theorem move (spec : Spec p V) (c : Context V rest m [⟨d,h⟩]) (distinct : d.id ≠ id)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 5 ≤ 2^31)
    (next : ∀ (out : Memory) (s : Site), s.id = id →
      Context V rest out [⟨s,h⟩,⟨d,none⟩] → out.blocks.size = m.blocks.size + 5 →
      Goal p V γ out [⟨s,h⟩,⟨d,none⟩] k post) :
    Goal p V γ m [⟨d,h⟩] (.exec (f.move row col id d.id) :: k) post := by
  let dest : Fresh := ⟨m.blocks,id,lexical [⟨d,h⟩],rest⟩
  have start : dest.before = m := c.before _
  have prior : Context V dest.rest dest.before [⟨d,h⟩] := by rw [start]; exact c
  have bound : dest.destination.lookup d.id = .ok (.loc d.loc) := by
    simp [Memory.lookup,Fresh.destination,Fresh.named,dest,lexical,List.lookup,
      beq_eq_false_iff_ne.mpr distinct]
    rfl
  have rule := spec.move.declare (γ := γ) (vs := []) (d := d) (h := h)
    (i := info ty (f.atPos row col)) rfl
    (eval_ref (pos := f.atPos row (col+2)) (arg := f.atPos row (col+27)) bound)
    (prior.live _ (.head _)) prior.runtime ordinary room
  rw [start] at rule
  unfold Goal
  refine BIBase.Entails.trans ?_ (rule.use ?_)
  · rw [View.items]
    iintro ⟨W,H,-⟩
    iframe
  intro e out ev
  iintro ⟨W,%facts,H,D⟩
  obtain ⟨rfl,rfl,step,valid,empty⟩ := facts
  have after := prior.move step valid empty
  have size : out.blocks.size = m.blocks.size + 5 := by
    rw [step.size]
    simp [Fresh.destination,dest]
  have use := next out _ rfl after size
  simp only [Goal,View.items] at use
  simp only [resume,List.nil_append]
  iapply use
  iframe

end Theseus.Library.Unique.Caller
