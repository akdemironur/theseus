import Theseus.Library.Mini.Fields
import Theseus.Library.Mini.Publish
import Theseus.Library.RecordLocal

/-! A linked constructor call with a single by-reference argument. The
private receiver is retired before the enclosing scope takes ownership. -/
namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {r : Plan} {q : State} {i : Info} {k : Code}
  {vs : Stack} {fn id name : String} {arg : Expr} {a : Addr} {code : Stmt}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register dtorName (.loc f.site.loc) :: .initLocal i f.binding f.site.loc :: k

def tail (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .endCall fn .void :: .barrier :: .drop :: f.next i k

theorem launch (link : Header.Linked library p) (nz : f.bs.size ≠ 0)
    (runtime : f.before.constantFloor = none) (type : i.ty = ty)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,[Source.receiver ty,⟨id,.record name,true⟩],.void,code,true⟩)
    (kind : fn = ctorName ∨ fn = moveName)
    (valid : ∃ b, f.started.element a = .ok b) (budget : f.bs.size + 6 ≤ 2^31)
    (q : State) :
    launchCtor p i fn [0] (.initLocal i f.binding f.site.loc :: k)
      (.loc a :: vs) f.destination false =
    .live (.exec code :: f.tail i fn k) vs (f.frame id name a q 0) := by
  have direct := f.root q 0 nz runtime
  have body : constructorBody p i fn Source.record (.loc f.site.loc) [.loc a]
      vs (f.next i k) f.started =
      .ok (.live (.exec code :: f.tail i fn k) vs (f.frame id name a q 0)) := by
    have enter := Method.enterFunction_eq (cls := cls) (a := f.site.loc)
      (arg := .record id name a) (m := f.stage q 0) (k := .drop :: f.next i k)
      (setup := []) (vs := vs) (code := code) (result := .void) (barrier := true)
      defn direct.runtime (by rw [size]; exact budget) valid direct.recordName
    rcases kind with rfl | rfl
    all_goals
      change ((f.stage q 0).address (.loc f.site.loc)).bind (fun v =>
        enterFunction p _ [v,.loc a] (.drop :: f.next i k) vs (f.stage q 0)) = _
      rw [direct.address]
      exact enter
  change constructObject p i fn [0] (.initLocal i f.binding f.site.loc :: k)
    (.loc a :: vs) f.destination false = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link]
  change checked i ((f.destination.beginRecord Source.record.fields (some ty) p.records none
    none false (some f.site.loc)).bind (fun result => constructorBody p i fn Source.record
      result.2 [.loc a] vs (.register dtorName result.2 ::
        .initLocal i f.binding f.site.loc :: k) result.1)) = _
  rw [beginRecord nz budget]
  exact congrArg (fun result => checked i result) body

theorem complete (nz : f.bs.size ≠ 0) (notMain : fn ≠ "main") :
    To p (.live (f.tail i fn k) vs (f.frame id name a q 4))
      (.live k vs (f.after q)) := by
  let rest := Instr.barrier :: .drop :: f.next i k
  refine To.step (u := .live (.leave :: rest) (.unit :: vs) (f.frame id name a q 4)) ?_ rfl ?_
  · change [fallthrough fn .void rest vs (f.frame id name a q 4)] = _
    simp [fallthrough,notMain]
    rfl
  refine Method.leave.trans ?_
  refine To.step (u := .live (.drop :: f.next i k) (.unit :: vs)
    (Method.padded (f.stage q 4) 1)) rfl rfl ?_
  refine To.step (u := .live (f.next i k) vs (Method.padded (f.stage q 4) 1)) rfl rfl ?_
  refine (To.register dtorName (.loc f.site.loc)).trans ?_
  rw [publish]
  refine RecordLocal.finish (id := f.id) (cls := cls) ?_
  simp [Memory.phaseAt,show f.site.loc.block = f.site.root from rfl,show f.site.root ≠ 0 from nz,
    f.after_root q]
  rfl

theorem construct (link : Header.Linked library p) (type : i.ty = ty)
    (h : PlanLayout f.before r) (ref : Eval p arg f.destination (.loc r.loc) f.destination)
    (space : f.bs.size + 6 ≤ 2^31) :
    Exec p (f.stmt i arg) f.before (f.after (State.empty r)) := by
  have small : r.loc.block < f.bs.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  have nz : f.bs.size ≠ 0 := by omega
  have valid : ∃ b, f.started.element r.loc = .ok b :=
    ⟨_,(f.prior_plan (State.empty r) h 0).direct.element⟩
  intro k vs
  refine (RecordLocal.beginCtor (id := f.id) (cls := cls) (f.reserve space)).trans ?_
  refine (To.constructOne ref (launch link nz h.direct.runtime type
    (id := "d22") (name := planCls) (code := Source.ctor.body)
    (Source.ctor_def link) (.inl rfl) valid space (State.empty r))).trans ?_
  exact (empty_body h _ _).trans (complete nz (by decide))

end Theseus.Library.Mini.Fresh
