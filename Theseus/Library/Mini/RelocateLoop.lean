import Theseus.Library.Mini.RelocateStep

/-! The variant counts unvisited elements. No charge, allocation or
throwing path intervenes between the first move and publication. Each
iteration binds two names and consumes one private method slot. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q u v w : State} {s t : Site} {j i : Nat} {b : Budget}
  {xs : List Int} {k : Code} {vs : Stack}

theorem writes_eq (src : q.SameStorage v) (dst : u.SameStorage w) (j : Nat) :
    writes v w j = writes q u j := by
  funext r
  simp only [writes,src.inside_eq,dst.inside_eq]

theorem traverse (link : Header.Linked library p) (f : Frame m s q t u j i b)
    (values : Prefix xs q u i) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+(q.size-i) ≤ 2^31) :
    ∃ out v w, To p (.live (test ++ k) vs m) (.live k vs out) ∧
      Changes m out (q.size-i) (writes q u j) ∧
      q.SameStorage v ∧ u.SameStorage w ∧ Frame out s v t w j q.size b ∧
      w.contents = xs ∧ v.contents = List.replicate q.size 0 := by
  generalize remain : q.size-i = n
  induction n generalizing m q u i with
  | zero =>
    have done : i = q.size := Nat.le_antisymm values.bound (by omega)
    subst i
    have stop := f.guard_eval (p := p)
    rw [decide_eq_false (Nat.lt_irrefl _)] at stop
    exact ⟨m,q,u,(stop _ _).trans (To.choose (b := false) rfl),
      Changes.refl _ _,.refl _,.refl _,f,values.finish f.length rfl⟩
  | succ n ih =>
    have lt : i < q.size := by omega
    have yes := f.guard_eval (p := p)
    rw [decide_eq_true lt] at yes
    have enter : To p (.live (test ++ k) vs m) (.live (.exec body :: again :: k) vs m) :=
      (yes _ _).trans (To.choose (b := true) rfl)
    obtain ⟨x,src⟩ : ∃ x, q.Borrow i x := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨y,dst⟩ : ∃ y, u.Borrow i y :=
      ⟨_,List.getElem?_eq_getElem (show i < u.size by rw [f.length];exact lt)⟩
    obtain ⟨mid,delta,frame,path⟩ := step (vs := vs) link f src dst ordinary (by omega)
    have a := src.storage 0
    have d := dst.storage x.value
    obtain ⟨out,v,w,run,change,old,tmp,final,hv,hw⟩ :=
      ih frame (values.step src dst) (by rw [a.size,delta.size];omega) (by rw [a.size];omega)
    rw [writes_eq a d] at change
    rw [a.size] at final hw
    refine ⟨out,v,w,enter.trans (path.trans run),?_,a.trans old,d.trans tmp,final,hv,hw⟩
    simpa only [Nat.add_comm 1] using delta.trans change

theorem move_loop (link : Header.Linked library p) (f : Frame m s q t u j 0 b)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+q.size ≤ 2^31) :
    ∃ out v w, To p (.live (.exec loop :: k) vs m) (.live k vs out) ∧
      Changes m out q.size (writes q u j) ∧
      q.SameStorage v ∧ u.SameStorage w ∧ Frame out s v t w j q.size b ∧
      w.contents = q.contents ∧ v.contents = List.replicate q.size 0 := by
  obtain ⟨out,v,w,run,post⟩ := traverse (vs := vs) link f (Prefix.start _ _) ordinary room
  exact ⟨out,v,w,(Segment.one rfl rfl).trans run,post⟩

end Theseus.Library.Mini.Relocate
