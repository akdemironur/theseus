import Theseus.Library.Mini.RelocateBind

/-! One nonthrowing move iteration, including scope exit. The only
new slot is the assignment receiver, retired before the increment. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

abbrev test := loopTest guard body .skip
abbrev again := Instr.again guard body .skip
def next (m : Memory) (j i : Nat) := put m ⟨j,0⟩ (counter i) (.num (i+1 : Nat))

variable {p : Program} {m mid out : Memory} {q u v w : State} {s t : Site} {j i : Nat} {b : Budget}
  {x y : Item} {k : Code} {vs : Stack}

theorem Frame.increment (f : Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y)
    (effect : Changes (aliases m y x) mid 1 (Tracked.Transfer.writes y x)) :
    let out := next mid j i
    Exec p advance mid out ∧ Changes mid out 0 (j = ·) ∧
    Slot out ⟨j,0⟩ (counter (i+1)) 0 .int .live (.num (i+1 : Nat)) := by
  have lt : i < limit := Nat.lt_of_lt_of_le src.within
    (Nat.le_trans f.original.layout.legal.space f.original.layout.legal.limit)
  have fits : Fits ((i : Int)+1) := by unfold Fits; unfold limit at lt; omega
  have one : Eval p (.lit (Source.info "141:12") 1) mid (.num 1) mid := Eval.lit
  have name : mid.lookup "d31" = .ok (.loc ⟨j,0⟩) := by
    simp only [Memory.lookup,effect.scopes]
    exact f.cursor
  have left : Eval p (Source.variableAt "141:7" "d31" .int) mid (.loc ⟨j,0⟩) mid := Eval.var name
  have free : ¬Tracked.Transfer.writes y x j := by
    rintro (hit|hit)
    · exact f.outside.2 (.inl (.inr (.inr ⟨y,dst.mem,hit⟩)))
    exact f.outside.1 (.inl (.inr (.inr ⟨x,src.mem,hit⟩)))
  have slot := f.slot.transport (out := mid)
    (effect.same j (Array.getElem?_eq_some_iff.mp f.slot.present).choose free)
    (effect.runtime f.original.runtime)
  have step := eval_increase (i := Source.info "141:7" .int .lvalue) rfl one left slot fits
  rw [show (i : Int)+1 = ((i+1 : Nat) : Int) by simp] at step
  exact ⟨Exec.discard step,Changes.write slot _ rfl,slot.after trivial⟩

theorem Frame.resume (f : Frame m s q t u j i b) (same : q.SameStorage v) (other : u.SameStorage w)
    (effect : Changes m out 1 (writes q u j))
    (old : Ready out s v) (tmp : Ready out t w)
    (slot : Slot out ⟨j,0⟩ (counter (i+1)) 0 .int .live (.num (i+1 : Nat))) :
    Frame out s v t w j (i+1) b := by
  have names (id) : out.lookup id = m.lookup id := by simp only [Memory.lookup,effect.scopes]
  obtain ⟨a,look,nz,away,free,ne,atSelf⟩ := f.receiver
  have untouched : ¬writes q u j a := by
    rintro (hit|hit|eq)
    · exact away (.inl (.inr (.inr hit)))
    · exact free (.inl (.inr (.inr hit)))
    exact ne eq
  have atSelf' := (effect.same a (Array.getElem?_eq_some_iff.mp atSelf).choose untouched).trans atSelf
  rw [← same.touches] at away
  rw [← other.touches] at free
  have ctx : Context out s v := ⟨a,(names _).trans look,nz,away,atSelf'⟩
  refine ⟨⟨old,tmp,?_,f.legal,?_,?_,?_,(names _).trans f.lookup,ctx⟩,?_,
    (names _).trans f.cursor,slot,?_,a,(names _).trans look,nz,away,free,ne,atSelf'⟩
  · rw [same.plan]
    exact f.plan.transport (fun r hit lt => effect.same r lt (f.plan_free r hit)) old.runtime
  · rw [other.plan,same.plan,f.shared]
  · rw [same.size,other.cap]; exact f.space
  · rw [same.owns,other.owns]; exact f.apart
  · rw [same.size,other.size,f.length]
  · rw [same.touches,other.touches]; exact f.outside

theorem Frame.replace (f : Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y)
    (effect : Changes (aliases m y x) mid 1 (Tracked.Transfer.writes y x))
    (held : ItemAt mid u.plan (Tracked.changed y x.value))
    (reset : ItemAt mid q.plan (Tracked.changed x 0))
    (bump : Changes mid out 0 (j = ·))
    (slot : Slot out ⟨j,0⟩ (counter (i+1)) 0 .int .live (.num (i+1 : Nat))) :
    let after : Memory := ⟨out.blocks,m.scopes⟩
    Changes m after 1 (writes q u j) ∧
    Frame after s (q.replace i x 0) t (u.replace i y x.value) j (i+1) b := by
  intro after
  have old : Ready mid s (q.replace i x 0) := by
    refine f.original.replace src reset (by unfold Fits; decide) ?_
    intro r touch outside lt
    refine effect.same _ lt (not_or_intro ?_ outside)
    intro hit
    have owned : u.owns t r := .inr (.inr ⟨y,dst.mem,hit⟩)
    rcases touch with own|pl
    · exact f.apart r own owned
    exact f.tmp.layout.external _ owned (f.shared.symm ▸ pl)
  have tmp : Ready mid t (u.replace i y x.value) := by
    refine f.tmp.replace dst held (f.original.layout.legal.representable _ src.mem) ?_
    intro r touch outside lt
    refine effect.same _ lt (not_or_intro outside ?_)
    intro hit
    have owned : q.owns s r := .inr (.inr ⟨x,src.mem,hit⟩)
    rcases touch with own|pl
    · exact f.apart r owned own
    exact f.original.layout.external _ owned (f.shared ▸ pl)
  have delta := (effect.widen (V := writes q u j) (by
    rintro r (hit|hit)
    · exact .inr (.inl ⟨y,dst.mem,hit⟩)
    exact .inl ⟨x,src.mem,hit⟩)).trans (bump.widen (fun _ eq => .inr (.inr eq)))
  have effect' : Changes m after 1 (writes q u j) :=
    ⟨rfl,delta.size,delta.retired,delta.dead,delta.shape,delta.same⟩
  have toSrc := src.storage 0
  have toDst := dst.storage x.value
  refine ⟨effect',f.resume toSrc toDst effect' ?_ ?_
    (slot.transport rfl f.original.runtime)⟩
  · refine old.transport ?_ f.original.runtime
    intro r own lt
    change (q.replace i x 0).touches s r at own
    rw [toSrc.touches] at own
    exact bump.same r lt (by rintro rfl; exact f.outside.1 own)
  · refine tmp.transport ?_ f.original.runtime
    intro r own lt
    change (u.replace i y x.value).touches t r at own
    rw [toDst.touches] at own
    exact bump.same r lt (by rintro rfl; exact f.outside.2 own)

theorem step (link : Header.Linked library p) (f : Frame m s q t u j i b)
    (src : q.Borrow i x) (dst : u.Borrow i y) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) :
    ∃ out, Changes m out 1 (writes q u j) ∧
      Frame out s (q.replace i x 0) t (u.replace i y x.value) j (i+1) b ∧
      To p (.live (.exec body :: again :: k) vs m) (.live (test ++ k) vs out) := by
  obtain ⟨mid,path,effect,held,reset⟩ := f.transfer (k := again :: k) (vs := vs)
    link src dst (fun _ _ => ordinary _ _) room
  obtain ⟨exec,bump,slot⟩ := f.increment (p := p) src dst effect
  obtain ⟨change,frame⟩ := f.replace src dst effect held reset bump slot
  let last := next mid j i
  have scopes : last.scopes = (aliases m y x).scopes := bump.scopes.trans effect.scopes
  have empty : last.actions = [] := by simp only [Memory.actions,scopes]; rfl
  have eq : last.leave = ⟨last.blocks,m.scopes⟩ := by simp only [Memory.leave,scopes]; rfl
  refine ⟨_,change,frame,path.trans ((exec _ _).trans ((To.leave empty).trans ?_))⟩
  rw [eq]
  exact To.step (u := .live (.exec .skip :: (test ++ k)) vs ⟨last.blocks,m.scopes⟩)
    rfl rfl (Exec.skip _ _)

end Theseus.Library.Mini.Relocate
