import Theseus.Library.Dynamic.ClientSave
import Theseus.Library.Dynamic.Rules
import Theseus.Library.Reverse.ClientCleanup

/-! Consume the dynamic owner with the entire array, then read the saved
integer and discharge both local declarations in reverse order. -/

noncomputable section
namespace Theseus.Library.Dynamic.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
open Reverse.Client (code result Footprint Locals finish_regions regions)
local bi (IProp CppGF)

def remaining (j : Nat) (x : Int) : Locals :=
  [(j,.int,[.num x]),(1,.ptr .int,[.ptr base])]

variable {p : Program} {d : Layout} {m : Memory} {n : Nat}
  {γ : GName} {x : Int} {xs : List Int} {k : Code} {post : Post}

theorem Context.simple (h : Context d n m) : Simple (d.saved m x) 2 := by
  obtain ⟨b,a,plain⟩ := h.buffer
  exact ⟨rfl,b,h.old _ a.present,plain⟩

theorem Context.footprint (h : Context d n m) :
    Footprint (released (d.saved m x) 2) [m.blocks.size,1] := by
  refine ⟨⟨[(d.answerId,addr m),(d.dataId,⟨1,0⟩)],rfl⟩,?_⟩
  intro j c hc
  obtain ⟨_,b,hb,_⟩ := h.simple (x := x)
  have ne : j ≠ 2 := by
    intro eq
    subst j
    simp [released_at hb] at hc
  rw [released_other _ ne] at hc
  by_cases last : j = m.blocks.size
  · subst j
    have present := (d.target m).present ((d.target m).liveInt x)
    cases Option.some.inj (Option.some.inj (hc.symm.trans present))
    exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩
  have old : m.blocks[j]? = some (some c) := by
    simpa [Layout.saved,Layout.target,Site.install,Array.getElem?_push,last] using hc
  have one := (h.complete j c old).resolve_right ne
  subst j
  cases Option.some.inj (Option.some.inj (old.symm.trans h.pointer))
  exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩

theorem Context.answer (h : Context d n m) :
    Eval p d.result (released (d.saved m x) 2) (.num x) (released (d.saved m x) 2) := by
  have loc : (released (d.saved m x) 2).lookup d.answerId = .ok (.loc (addr m)) := by
    simp [Memory.lookup,released,Layout.saved,Site.install,Layout.target,Site.addr,addr,
      Pure.pure,Except.pure]
  have slot : Slot (released (d.saved m x) 2) (addr m) ((d.target m).liveInt x)
      0 .int .live (.num x) := by
    have lt := h.nz
    refine ⟨by change m.blocks.size ≠ 0; omega,?_,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
    rw [released_other _ (by simp [addr]; omega)]
    exact (d.target m).present _
  exact eval_read (Eval.var loc) slot (by intro eq; cases eq)

theorem finish (h : Context d n m) :
    heap γ (released (d.saved m x) 2) ∗ localPtr γ ∗ localInt γ m.blocks.size x ⊢
      wp p (.live (code [.ret (some d.result)]) [] (released (d.saved m x) 2)) [] (result x) := by
  refine BIBase.Entails.trans ?_ (finish_regions (objects := remaining m.blocks.size x)
    (γ := γ) h.footprint h.answer)
  simp only [remaining,regions,localPtr,localInt,region,slice,integer,List.length_singleton]
  iintro ⟨W,⟨O,P⟩,A,X⟩
  iframe

theorem dispose (h : Context d xs.length m) (ne : d.dataId ≠ d.answerId)
    (next : heap γ (released (d.saved m x) 2) ∗ localPtr γ ∗ localInt γ m.blocks.size x ⊢
      wp p (.live k [] (released (d.saved m x) 2)) [] post) :
    heap γ (d.saved m x) ∗ slice γ base 0 xs ∗ held γ xs.length ∗ localInt γ m.blocks.size x ⊢
      wp p (.live (.exec d.dispose :: k) [] (d.saved m x)) [] post := by
  let i : Info := ⟨.void,.prvalue,d.pos 7 3⟩
  have ptr : Eval p (d.ptr 7 12) (d.saved m x) (.ptr base) (d.saved m x) := h.ptr _ ne
  have rule := delete_rule (γ := γ) (g := 0) (xs := xs) (i := i) (arr := true)
    ptr h.simple (by simp) (.drop :: k) []
  have first : To p (.live (.exec d.dispose :: k) [] (d.saved m x))
      (.live (.eval (.deleteObj i true (d.ptr 7 12)) :: .drop :: k) [] (d.saved m x)) :=
    Segment.one rfl rfl
  apply first.wp
  have framed := rule.frame iprop(localPtr γ ∗ localInt γ m.blocks.size x)
  refine BIBase.Entails.trans ?_ (Rule.use framed ?_)
  · unfold held base
    iintro ⟨W,S,⟨O,P⟩,X⟩
    iframe
  · intro e out ev
    unfold freed
    iintro ⟨W,%ok,P,X⟩
    obtain ⟨rfl,rfl,rfl,_⟩ := ok
    have drop : To p (.live (.drop :: k) [.unit] (released (d.saved m x) 2))
        (.live k [] (released (d.saved m x) 2)) := Segment.one rfl rfl
    simp only [resume,List.append_nil]
    iapply drop.wp next $$ [$W $P $X]

end Theseus.Library.Dynamic.Client
