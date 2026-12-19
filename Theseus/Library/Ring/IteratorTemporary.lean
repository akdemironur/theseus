import Theseus.Library.Ring.IteratorCreation
import Theseus.Library.Ring.IteratorTickets
import Theseus.Library.Ring.PopRule

/-! Materializing a returned class glvalue reuses the result slot.
A qualification conversion before binding the const comparison
parameter keeps exactly the same address and cleanup plan. -/
noncomputable section
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)
variable {f : IteratorResult} {p : Program} {s : Site} {q : Buffer Int} {b : Block}
  {k : Code} {vs : Stack} {loc : String} {receiver : Expr}

theorem temporary_eval (link : Header.Linked library p) (r : Readable s f.before q b)
    (tmp : ∀ id, f.dest ≠ .named id) (arg : Eval p receiver f.before.enter (.ptr s.loc) f.before.enter)
    (phase : Object.Ordinary k) (budget : f.limit) :
    To p (.live (.eval (temporary f.dest loc receiver) :: k) vs f.before.enter)
      (.live k (.loc f.site.loc :: vs) (f.after s.loc (f.dest.index q.count))) := by
  have atCall : To p (.live (.eval (.call (prvalue loc) f.dest.name [receiver]) ::
      f.destination (materialized loc) k) vs f.before.enter)
      (.live (f.destination (materialized loc) k) (.loc f.site.loc :: vs)
        (f.after s.loc (f.dest.index q.count))) := by
    have eq : f.initial = f.before.enter := by
      rcases f with ⟨bs,rest,dest⟩
      cases dest with
      | named id => exact (tmp id rfl).elim
      | first | past _ => rfl
    refine Arguments.call1.trans ((arg _ _).trans ?_)
    rw [← eq]
    exact endpoint link r rfl phase budget _
  rcases f with ⟨bs,rest,dest⟩
  cases dest with
  | named id => exact (tmp id rfl).elim
  | first => exact To.step rfl rfl (atCall.trans (Segment.one rfl rfl))
  | past qualified =>
    cases qualified
    · exact To.step rfl rfl (atCall.trans (Segment.one rfl rfl))
    · let call := Expr.call (prvalue loc) endName [receiver]
      let tail := Instr.cast (materialized loc) "MaterializeTemporaryExpr" :: k
      refine To.step (u := .live (.eval (.cast (prvalue loc) "NoOp" call) :: tail)
        vs (Memory.mk bs rest).enter) rfl rfl ?_
      refine To.step rfl rfl (atCall.trans ?_)
      let result : IteratorResult := ⟨bs,rest,.past true⟩
      refine To.step (u := .live tail (.loc result.site.loc :: vs)
        (result.after s.loc q.count)) rfl rfl ?_
      exact Segment.one rfl rfl

theorem acquire {n : Nat} {γ : GName} {xs : List Int} {state : State} {out : Memory}
    {shape : Memory → Prop} {result : Exit}
    (live : Live s n f.before) (rep : Represents q n xs)
    (path : To p state (resume k vs result out))
    (same : out.blocks = (f.after s.loc (f.dest.index q.count)).blocks)
    (rt : out.constantFloor = none) (post : shape out) :
    Rule γ p state f.before (ownBuffer s γ q) k vs
      (f.acquired iterator lifetime concrete s n γ xs result shape) := by
  obtain ⟨_,_,layout,_⟩ := live.layout
  have nz : f.bs.size ≠ 0 := by
    have bound := (Array.getElem?_eq_some_iff.mp layout.receiver.present).choose
    change _ < f.bs.size at bound
    omega
  have held := after_held (a := s.loc) (j := f.dest.index q.count) nz
  have current : Held f out :=
    held.preserve (fun _ b _ hb => ⟨b.cells,by rw [same]; exact hb⟩)
  have now : Live s n out :=
    live.extend (fun j lt => by rw [same]; exact (f.after_constructed _ _).prior j lt) rt
  refine Rule.lift (exit := result) (out := out) path ?_
  dsimp only [acquired,iterator,concrete,lifetime,representation]
  iintro ⟨H,R⟩
  imod issue nz layout.receiver.runtime same rt $$ H with ⟨H,I,T⟩
  rw [rep.count] at *
  imodintro
  iframe H I T
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,post,now,current,current.live rt⟩
  iexists q
  iframe R
  ipureintro
  exact rep

theorem temporary_spec (link : Header.Linked library p) :
    MakeTemporary p concrete iterator lifetime := by
  intro f s n xs γ receiver loc k vs live tmp arg phase budget
  change Live s n f.before at live
  refine expose_single (xs := xs) live ?_
  intro q b c u rep ready
  exact acquire live rep (temporary_eval (loc := loc) link ready.read tmp arg phase budget)
    rfl (after_runtime ready.layout.receiver.runtime) (f.after_constructed _ _)

end Theseus.Library.Ring.IteratorResult
