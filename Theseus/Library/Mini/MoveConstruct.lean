import Theseus.Library.Mini.Construct
import Theseus.Library.Mini.Transfer
import Theseus.Library.Mini.MoveAPI
import Theseus.Library.MethodExit
import Theseus.Library.Mini.GrowthPublish

/-! The move constructor reads each field of the donor by reference
before the first reset. Resetting the donor does not end its lifetime. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {f : Fresh} {t : Site} {r : State} {p : Program} {k : Code} {vs : Stack} {i : Info}
  {arg : Expr} {mid : Memory}

abbrev moving (f : Fresh) (t : Site) (r : State) :=
  f.frame "d23" cls t.loc r

theorem held (h : Ready f.before t r) (j : Nat) : Ready (moving f t r j) t r := by
  refine h.extend (fun a lt => ?_) h.runtime
  change a < f.bs.size at lt
  exact (Method.prior (m := f.stage r j) (by rw [Fresh.size]; omega)).trans (f.prior r j a lt)

private theorem initializers (h : Ready f.before t r) :
    To p (.live (.exec Source.move.body :: k) vs (moving f t r 0))
      (.live (Source.moveReset.map Instr.exec ++ .leave :: k) vs (moving f t r 4).enter) := by
  have small : t.loc.block < f.bs.size :=
    (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have nz : f.bs.size ≠ 0 := by omega
  have distinct : "d23" ≠ "this" := by decide
  have look (j : Nat) : (moving f t r j).lookup "d23" = .ok (.loc t.loc) := rfl
  have init (u : Column) (pos : String) : Exec p
      (.fieldInit u.field (Source.refLoad "d23" pos u.field))
      (moving f t r (u.number-1)) (moving f t r u.number) := by
    have load := (held h (u.number-1)).vector.read (p := p) u (look _) pos
    have put := Fresh.write (id := "d23") (name := cls) (a := t.loc) (q := r) nz h.runtime u
    cases u <;> exact Initializer.scalar load rfl (fun _ _ => rfl)
      (Fresh.receiver nz h.runtime distinct _) put
  exact Arguments.seq.trans ((init .plan "82:46" _ _).trans ((init .data "82:60" _ _).trans
    ((init .count "82:71" _ _).trans ((init .capacity "82:81" _ _).trans Arguments.block))))

theorem startCtor (link : Header.Linked library p) (type : i.ty = ty)
    (h : Ready f.before t r) (ref : Eval p arg f.destination (.loc t.loc) f.destination)
    (space : f.bs.size + 6 ≤ 2^31) :
    ∃ mid, To p (.live (.exec (stmt f i arg) :: k) vs f.before) (.live (f.next i k) vs mid) ∧
      Changes (f.stage r 4) mid 1 t.owns ∧ VectorAt mid t (State.empty r.plan) := by
  have small : t.loc.block < f.bs.size :=
    (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have nz : f.bs.size ≠ 0 := by omega
  have prior : Ready (f.stage r 0) t r := h.extend (f.prior r 0) h.runtime
  have valid : ∃ b, f.started.element t.loc = .ok b := ⟨_,prior.layout.vector.direct.element⟩
  have look : (moving f t r 4).enter.lookup "d23" = .ok (.loc t.loc) := rfl
  obtain ⟨out,run,change,donor⟩ :=
    reset (p := p) (k := .leave :: f.tail i moveName k) (vs := vs)
      (held h 4).enter.vector look "83:5" "83:14" "84:5" "84:11" "85:5" "85:13"
  have earlier (a : Nat) (hit : t.owns a) : a < (f.stage r 4).blocks.size := by
    have lt : a < f.bs.size := h.present (.inl (.inl hit))
    rw [Fresh.size]
    omega
  obtain ⟨ret,c⟩ := Method.Returning.changed (m := f.stage r 4) (cls := cls)
    (a := f.site.loc) (arg := .record "d23" cls t.loc) change rfl
    (fun hit => Nat.lt_irrefl _ (earlier _ hit))
  refine ⟨_,?_,c,donor.transport ?_ h.runtime⟩
  · refine (RecordLocal.beginCtor (id := f.id) (cls := cls) (f.reserve space)).trans ?_
    refine (To.constructOne ref (Fresh.launch link nz h.runtime type
      (id := "d23") (name := cls) (code := Source.move.body)
      (Source.move_def link) (.inr rfl) valid space r)).trans ?_
    refine (initializers h).trans (run.trans ?_)
    refine (ret.normal (fn := moveName) (k := .barrier :: .drop :: f.next i k)
      (by decide)).trans ?_
    exact To.step rfl rfl (Segment.one rfl rfl)
  intro a hit _
  simp [Method.restored,Nat.ne_of_gt (earlier _ hit)]

/-! After the constructor has returned, the new lifetime owns the original
storage. The old object remains live and shares the same plan. -/
private def registered (f : Fresh) (mid : Memory) : Memory :=
  ⟨mid.blocks.setIfInBounds f.bs.size (some (f.site.header .live)),f.scheduled :: f.rest⟩

private theorem publish (h : Ready f.before t r)
    (change : Changes (f.stage r 4) mid 1 t.owns) (reset : VectorAt mid t (State.empty r.plan)) :
    To p (.live (f.next i k) vs mid) (.live k vs (registered f mid)) ∧
      Moved f t (registered f mid) ∧ Ready (registered f mid) f.site r ∧
      Ready (registered f mid) t (State.empty r.plan) := by
  let out := registered f mid
  have small : t.loc.block < f.bs.size :=
    (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have nz : f.bs.size ≠ 0 := by omega
  have rt : out.constantFloor = none := h.runtime
  have size : mid.blocks.size = f.bs.size+6 := by rw [change.size,Fresh.size]
  have later (j : Nat) (lo : f.bs.size ≤ j) : ¬t.owns j := by
    intro hit
    have lt : j < f.bs.size := h.present (.inl (.inl hit))
    omega
  have kept (j : Nat) (ne : f.bs.size ≠ j) : out.blocks[j]? = mid.blocks[j]? := by
    simp [out,registered,ne]
  have header : out.blocks[f.site.root]? = some (some (f.site.header .live)) := by
    simp [out,registered,Fresh.site,size]
  have moved : Moved f t out := by
    refine ⟨rfl,rt,by simp [out,registered,size],?_,?_⟩
    · rw [kept _ (by omega)]
      exact change.retired _ (by rw [Fresh.size]) (by omega)
    intro j lt no
    rw [kept _ (by omega),change.same j (by rw [Fresh.size]; omega) no,f.prior r 4 _ lt]
  have plan : PlanLayout out r.plan := h.layout.plan.transport
    (fun j own lt => moved.other j lt (fun hit => h.layout.external j (.inl hit) own)) rt
  have emptyVec : VectorAt out t (State.empty r.plan) := by
    refine reset.transport ?_ rt
    intro j hit _
    exact kept j (fun eq => later j (Nat.le_of_eq eq) hit)
  have fullVec : VectorAt out f.site r := by
    refine (f.after_vector r nz h.runtime).transport ?_ rt
    intro j hit _
    have lo : f.bs.size ≤ j := hit.1
    have hi : j ≤ f.bs.size + 4 := hit.2
    by_cases eq : j = f.site.root
    · rw [eq,header,f.after_root r]
    rw [kept j (Ne.symm eq),change.same j (by rw [Fresh.size]; omega) (later _ lo)]
    change j ≠ f.bs.size at eq
    slot_lookup [Fresh.stage,Fresh.after,Fresh.objects]
  refine ⟨?_,moved,adopt h fullVec plan ?_ ?_ ?_,
    empty (q := r) emptyVec plan (fun j hit => h.layout.external j (.inl hit))⟩
  · have pending := (change.same f.bs.size (by rw [Fresh.size]; omega) (later _ (by omega))).trans
      (f.root r 4 nz h.runtime).present
    refine (To.register dtorName (.loc f.site.loc)).trans ?_
    rw [Growth.publish (f := f) change.scopes pending]
    refine RecordLocal.finish (id := f.id) (cls := cls) ?_
    change out.phaseAt f.site.loc.block = _
    simp [Memory.phaseAt,show f.site.loc.block = f.site.root from rfl,show f.site.root ≠ 0 from nz,
      header]
    rfl
  · exact fun j dyn lt => moved.other j lt (fun member => h.layout.distinct j member dyn)
  · exact fun _ hit a => Nat.not_lt_of_ge hit.1 (h.present (.inr a))
  · exact fun _ hit a => Nat.not_lt_of_ge hit.1 (h.present (.inl (.inr a)))

theorem construct (link : Header.Linked library p) (type : i.ty = ty)
    (h : Ready f.before t r) (ref : Eval p arg f.destination (.loc t.loc) f.destination)
    (space : f.bs.size + 6 ≤ 2^31) :
    ∃ out, To p (.live (.exec (stmt f i arg) :: k) vs f.before) (.live k vs out) ∧
      Moved f t out ∧ Ready out f.site r ∧ Ready out t (State.empty r.plan) := by
  obtain ⟨mid,run,change,donor⟩ := startCtor (k := k) (vs := vs) link type h ref space
  obtain ⟨finish,post⟩ := publish (k := k) (vs := vs) (p := p) (i := i) h change donor
  exact ⟨_,run.trans finish,post⟩

end Theseus.Library.Mini.Transfer
