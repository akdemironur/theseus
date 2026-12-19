import Theseus.Library.Unique.UseReset

/-! An initializer may call release on another local. The new owner
receives its asset. The two temporary slots retired by release must
remain holes even after the constructor runs. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m mid out : Memory} {xs : List Item}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h : Holding} {dest : Fresh}
  {s d : Site} {f : File} {row : Nat} {pos id : String}

theorem empty (spec : Spec p V) (c : Context V rest m xs) (room : m.blocks.size + 3 ≤ 2^31)
    (next : ∀ (out : Memory) (s : Site), s.id = id →
      Context V rest out (⟨s,none⟩::xs) → out.blocks.size = m.blocks.size + 3 →
      Goal p V γ out (⟨s,none⟩::xs) k post) :
    Goal p V γ m xs (.exec (decl id pos emptyName []) :: k) post := by
  let dst : Fresh := ⟨m.blocks,id,lexical xs,rest⟩
  have start : dst.before = m := c.before _
  have prior : Context V dst.rest dst.before xs := by rw [start]; exact c
  have rule := spec.empty.declare (f := dst) (γ := γ) (k := k) (vs := [])
    (i := info ty pos) rfl prior.nz prior.runtime room
  rw [start] at rule
  unfold Goal
  refine BIBase.Entails.trans ?_ ((rule.frame (V.items γ xs)).use ?_)
  · iintro ⟨W,F⟩; iframe
  intro e out ev
  unfold created
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,step,valid⟩ := facts
  have run := next out _ rfl (prior.empty step valid)
    (by rw [step.size]; simp [Fresh.destination,dst])
  unfold Goal at run
  rw [View.items] at run
  simp only [resume,List.nil_append]
  iapply run $$ [$W $H $F]

theorem Context.take (c : Context V dest.rest dest.before [⟨s,none⟩,⟨d,h⟩])
    (away : (Item.mk s none).Away ⟨d,h⟩)
    (step : Post dest.destination mid 2 (· = d.member) none)
    (create : Created dest mid out 3 (fun _ => False))
    (new : V.valid out (dest.site mid) h) (empty : V.valid out d none) :
    Context V dest.rest out [⟨dest.site mid,h⟩,⟨s,none⟩,⟨d,none⟩] := by
  have src : V.valid dest.before d h := c.live _ (.tail _ (.head _))
  have other : V.valid dest.before s none := c.live _ (.head _)
  have size : dest.bs.size < mid.blocks.size := by rw [step.size]; simp [Fresh.destination]; omega
  have same : ∀ j, j < dest.bs.size → j ≠ d.member → out.blocks[j]? = dest.bs[j]? := by
    intro j lt ne
    have a := create.other j (Nat.lt_trans lt size) (Nat.ne_of_lt lt) id
    have b := step.other j (by simp [Fresh.destination]; omega) ne (by simp)
    exact (a.trans b).trans (dest.prior lt)
  have flow : Flow dest.before out [] :=
    Flow.change (q := none) (Nat.le_trans (Nat.le_of_lt size) (by rw [create.size]; omega))
      trivial (V.member src.1) (V.member empty.1).missing (fun _ lt ne _ => same _ lt ne)
      (by simp)
  have keep : V.valid out s none := by
    refine ⟨V.frame other.1 ?_,trivial⟩
    intro j w
    exact same j (V.in_bounds other.1 w) fun eq =>
      Item.disjoint (a := ⟨s,none⟩) (b := ⟨d,h⟩) other src away (.inl w) (.inl (.inr eq))
  refine c.created create flow new (by simpa [View.liveItems] using And.intro keep empty) rfl ?_ ?_
  · intro j old
    simp only [owns_cons,Item.owns] at old ⊢
    rcases old with w|(w|w)|w
    · exact .inr (.inl w)
    · exact .inr (.inr (.inl (.inl w)))
    · exact .inl (.inr w)
    · exact .inr (.inr (.inr w))
  · rintro j lo hi ⟨b,hb⟩
    by_cases eq : j = dest.bs.size
    · exact owns_cons.mpr (.inl (.inl (.inl eq)))
    have retired := step.retired j (by simp [Fresh.destination]; omega) hi
    cases hb.symm.trans ((create.other j hi eq id).trans retired)

theorem take (spec : Spec p V) (c : Context V rest m [⟨s,none⟩,⟨d,h⟩])
    (ne : d.id ≠ s.id) (distinct : d.id ≠ id) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 6 ≤ 2^31)
    (next : ∀ (out : Memory) (b : Site), b.id = id →
      Context V rest out [⟨b,h⟩,⟨s,none⟩,⟨d,none⟩] → out.blocks.size = m.blocks.size + 6 →
      Goal p V γ out [⟨b,h⟩,⟨s,none⟩,⟨d,none⟩] k post) :
    Goal p V γ m [⟨s,none⟩,⟨d,h⟩] (.exec (f.take row id d.id) :: k) post := by
  let dst : Fresh := ⟨m.blocks,id,lexical [⟨s,none⟩,⟨d,h⟩],rest⟩
  have start : dst.before = m := c.before _
  have prior : Context V dst.rest dst.before [⟨s,none⟩,⟨d,h⟩] := by rw [start]; exact c
  have bound : dst.destination.lookup d.id = .ok (.loc d.loc) := by
    simp [Memory.lookup,Fresh.destination,Fresh.named,dst,lexical,List.lookup,
      beq_eq_false_iff_ne.mpr distinct,beq_eq_false_iff_ne.mpr ne]
    rfl
  have src : V.valid dst.before d h := prior.live _ (.tail _ (.head _))
  have rule := spec.readopt (γ := γ) (vs := []) (f := dst)
    (i := info ty (f.atPos row 15)) (o := info (.ptr .int) (f.atPos row 17)) rfl
    (V.receiver (pos := f.atPos row 17) (u := info ty (f.atPos row 17) .lvalue)
      (V.reserve src).1 bound) src prior.runtime ordinary room
  rw [start] at rule
  refine focus (.refl _) fun apart => ?_
  unfold Goal
  refine BIBase.Entails.trans ?_ ((rule.frame (V.own γ s none)).use ?_)
  · simp only [View.items]
    iintro ⟨W,F,D,-⟩; iframe
  intro e out ev
  unfold transferred
  iintro ⟨W,⟨%mid,%facts,B,D⟩,F⟩
  obtain ⟨rfl,rfl,step,create,valid,empty⟩ := facts
  have after := prior.take (apart _ (.head _)) step create valid empty
  have run := next out _ rfl after
    (by rw [create.size,step.size]; simp [Fresh.destination,dst])
  simp only [Goal,View.items] at run
  simp only [resume,List.nil_append]
  iapply run
  iframe

end Theseus.Library.Unique.Caller
