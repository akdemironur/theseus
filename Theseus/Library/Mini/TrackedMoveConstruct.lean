import Theseus.Library.Mini.TrackedAssign
import Theseus.Library.Mini.TrackedPublish

/-! The rvalue constructor completes its two member initializers
before emptying the source. There is no call to the copy hook. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

variable {p : Program} {f : Build} {src : Item} {e : Expr}
  {i : Info} {k : Code} {vs : Stack} {s t : String}

def moved (f : Build) (src : Item) : Build :=
  {f with m := replace f.m src 0}

theorem moved_x (f : Build) (src : Item) : (f.moved src).x = f.x := by
  simp [moved,replace,put,x]

abbrev moveBody (f : Build) (src : Item) := (f.frame (.ref "d8" src) 2).enter

def endMove (f : Build) (i : Info) (k : Code) :=
  Instr.endCall trackedMoveName .void :: .barrier :: .drop :: f.publish i k

theorem move_start (link : Header.Linked library p) (h : ItemAt f.m f.q src)
    (room : f.x.root + 4 ≤ 2^31) (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    To p (.live (.eval (.construct (⟨trackedTy,.prvalue,s⟩ : Info) trackedMoveName [e]) ::
        .heapObject i :: k) vs f.m.enter)
      (.live (.exec Source.trackedMove.body :: f.endMove i k) vs (f.frame (.ref "d8" src) 0)) := by
  have rt := h.plan.runtime
  have nz : f.x.root ≠ 0 := by
    have lt := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
    change f.m.blocks.size ≠ 0
    omega
  have obj := f.direct 0 nz rt
  have orig := h.layout.direct.transport (out := f.started)
    (f.prior 0 _ (Array.getElem?_eq_some_iff.mp h.layout.direct.present).choose) rt
  refine To.constructOne read (launch (args := [.loc src.loc]) link nz (by omega) rfl ?_)
  change (f.started.address (.loc f.x.loc)).bind (fun ptr =>
    enterFunction p trackedMoveName [ptr,.loc src.loc] (.drop :: f.publish i k) vs f.started) = _
  rw [obj.address]
  refine Method.enterFunction_eq (arg := .record "d8" trackedCls src.loc)
    (a := f.x.loc) (cls := trackedCls) (fn := trackedMoveName) (result := .void)
    (code := Source.trackedMove.body) (barrier := true) (setup := []) (k := .drop :: f.publish i k)
    (m := f.started) (vs := vs) (Source.trackedMove_def link) rt ?_ ⟨_,orig.element⟩ obj.recordName
  simpa [started,Method.Arg.cost,x] using room

theorem moved_body (h : ItemAt f.m f.q src) :
    replace (f.moveBody src) src 0 = (f.moved src).moveBody src := by
  have lt : src.payload.block < f.m.blocks.size :=
    (Array.getElem?_eq_some_iff.mp h.payload.present).choose
  have same : (f.moved src).building = f.building := by
    unfold building temporary
    rw [moved_x]
  have step : replace (f.stage 2) src 0 = (f.moved src).stage 2 := by
    simp only [stage,blocks,payload,pointer,owned,same,moved_x]
    simp (disch := omega) [moved,replace,put,Array.setIfInBounds,Array.set_push,lt]
    repeat' first | rfl | omega | split
  change replace (Method.body trackedCls f.x.loc (.record "d8" trackedCls src.loc)
    (f.stage 2)) src 0 = Method.body trackedCls (f.moved src).x.loc (.record "d8" trackedCls src.loc)
      ((f.moved src).stage 2)
  rw [moved_x,← step]
  exact Method.put_body (h.payload.transport (out := f.stage 2) (f.prior 2 _ lt) h.payload.runtime)

theorem move_body (h : ItemAt f.m f.q src) (v : f.value = src.value) :
    Exec p Source.trackedMove.body (f.frame (.ref "d8" src) 0)
      ((f.moved src).frame (.ref "d8" src) 2) := by
  have nz : f.x.root ≠ 0 := by
    have lt := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
    change f.m.blocks.size ≠ 0
    omega
  obtain ⟨a,b⟩ := ref_fields (p := p) (id := "d8") (Members.dynamic h) v nz (by decide)
    "29:41" "29:56"
  have sourceAt : Members (f.moveBody src) f.q src :=
    (Members.dynamic h).transport (fun j _ lt => frame_prior (o := .ref "d8" src) 2 j lt)
      h.plan.runtime
  have clear := reset (p := p) (id := "d8") sourceAt rfl "30:5" "30:15"
  rw [moved_body h] at clear
  intro k vs
  exact Arguments.seq.trans ((a _ _).trans ((b _ _).trans
    (Arguments.block.trans ((clear _ _).trans (To.leave rfl)))))

theorem new_move (link : Header.Linked library p) (h : ItemAt f.m f.q src)
    (v : f.value = src.value) (room : f.m.blocks.size + 4 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    Eval p (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
      (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedMoveName [e])))
      f.m.enter (.ptr f.x.loc) ((f.moved src).allocated 1).enter := by
  intro k vs
  let i := (⟨ptrTy,.prvalue,s⟩ : Info)
  let g := f.moved src
  have nz : g.x.root ≠ 0 := by
    have lt := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
    rw [show g.x = f.x from moved_x _ _]
    change f.m.blocks.size ≠ 0
    omega
  refine To.step rfl rfl ((move_start (i := i) (s := t) link h room read).trans ?_)
  refine (move_body h v _ _).trans ?_
  have eq : f.publish i k = g.publish i k := by unfold publish g; rw [moved_x]
  unfold endMove
  change To p (.live (.endCall trackedMoveName .void :: .barrier :: .drop :: f.publish i k) vs _) _
  rw [eq]
  refine To.step (u := .live (.leave :: .barrier :: .drop :: g.publish i k)
    (.unit :: vs) (g.frame (.ref "d8" src) 2)) rfl rfl ?_
  refine Method.leave.trans ?_
  refine To.step (u := .live (.drop :: g.publish i k) (.unit :: vs) (g.complete 1)) rfl rfl ?_
  rw [← moved_x f src]
  exact To.step rfl rfl (finish (count := 1) nz)

end Theseus.Library.Mini.Tracked.Build
