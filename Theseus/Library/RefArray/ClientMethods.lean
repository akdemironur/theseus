import Theseus.Library.RefArray.ClientSyntax

/-! Open client calls against the public contracts. The final
projection may read the scalar itself or a member of an external
object. Multiple exchanges compose without knowledge of their bodies. -/
noncomputable section
namespace Theseus.Library.RefArray.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {p : Program} {m : Memory} {d : Template} {f : Local}
  {E : Element α} {V : View α} {xs : List α} {x y : α} {calls : List Call}
  {b : Block} {γ : GName} {R : Assertion} {Φ : Post} {t : Tail}
  {k : Code} {a : Addr} {value : Int} {via : Option String}

theorem prepare :
    To p (.live (.exec (t.result d f.name via) :: finish) [] m)
      (.live (.eval (t.get d f.name) :: t.follow via) [] m) := by
  let e := t.project (t.get d f.name) via
  refine To.step (u := .live (.eval (.cast ⟨.int,.prvalue,t.read⟩ "LValueToRValue" e) ::
    leaving) [] m) rfl rfl ?_
  refine To.step (u := .live (.eval e :: t.load) [] m) rfl rfl ?_
  cases via with
  | none => exact .refl
  | some _ => exact Segment.one rfl rfl

theorem read (h : m.load (.loc a) = .ok (.num value)) :
    To p (.live t.load [.loc a] m) (.live leaving [.num value] m) := by
  refine Segment.one ?_ rfl
  change [applyCast ⟨.int,.prvalue,t.read⟩ "LValueToRValue" leaving [.loc a] m] = _
  simp [applyCast,pop,castValue,h,checked,Bind.bind,Except.bind]
  rfl

theorem project (h : Projection m a via value) :
    To p (.live (t.follow via) [.loc a] m) (.live (.leave :: ending) [.num value] m) := by
  suffices To p (.live (t.follow via) [.loc a] m) (.live leaving [.num value] m) from
    this.trans (Segment.one rfl rfl)
  cases via with
  | none => exact read h.read
  | some field =>
    obtain ⟨u,target,stored⟩ := h.read
    refine To.step (u := .live t.load [.loc u] m) ?_ rfl (read stored)
    change [readField ⟨.int,.lvalue,t.read⟩ field t.load [.loc a] m] = _
    simp [readField,pop,target,Bind.bind,Except.bind,checked,Pure.pure,Except.pure]

theorem access (spec : Spec p d V E) (live : V.live m d (f.site d))
    (ok : Handles m d (f.site d) E xs) (sc : m.scopes = (f.after d b).scopes)
    (idx : xs[t.j]? = some x) (fits : Fits t.j) (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ out, Changes m out 2 (f.site d).writes →
      iprop(heap γ out ∗ V.own γ (f.site d) E xs ∗ R ⊢
        wp p (.live (.leave :: ending) [.num (E.value x)] out) [] Φ)) :
    heap γ m ∗ V.own γ (f.site d) E xs ∗ R ⊢
      wp p (.live (.exec (t.result d f.name E.via) :: finish) [] m) [] Φ := by
  have self : Eval p (t.receiver d f.name) m (.ptr (f.site d).loc) m :=
    Object.addressOf (Eval.cast (Eval.var (Local.bind sc)) (by decide) rfl) (V.address live)
  have arg : Eval p (.lit ⟨.int,.prvalue,t.index⟩ t.j) m (.num t.j) m := by
    rw [← Automatic.Site.literal_int t.index fits]
    exact Eval.lit
  have phase : Object.Ordinary (t.follow E.via) := by cases E.via <;> intro m v <;> rfl
  apply prepare.wp
  have step := spec.access (γ := γ) (i := ⟨d.type,.lvalue,t.read⟩) (vs := [])
    live ok idx phase room self arg
  refine step [] Φ R ?_
  intro e out ev
  unfold post
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,effect,_,handles⟩ := facts
  have path := project (p := p) (t := t) (handles.project idx)
  simp only [resume,List.append_nil]
  iapply path.wp (next out (effect.widen (fun _ => Action.only_slots))) $$ [$W $H $F]

theorem exchange_many (spec : Spec p d V E) (live : V.live m d (f.site d))
    (ok : Handles m d (f.site d) E (ends x xs y)) (sc : m.scopes = (f.after d b).scopes)
    (phase : Object.Ordinary k) (room : m.blocks.size + 9*calls.length ≤ 2^31)
    (next : ∀ out, V.live out d (f.site d) → Handles out d (f.site d) E (swapped calls x xs y) →
      Changes m out (9*calls.length) (f.site d).writes →
      iprop(heap γ out ∗ V.own γ (f.site d) E (swapped calls x xs y) ∗ R ⊢ wp p (.live k [] out) [] Φ)) :
    heap γ m ∗ V.own γ (f.site d) E (ends x xs y) ∗ R ⊢
      wp p (.live ((calls.map (fun c => Instr.exec (call d f.name c))) ++ k) [] m) [] Φ := by
  induction calls generalizing m x y with
  | nil => exact next m live ok (.refl m _)
  | cons c calls ih =>
    let code := calls.map (fun c => Instr.exec (call d f.name c)) ++ k
    have ordinary : Object.Ordinary code := by
      unfold code
      clear ih next room code
      induction calls with
      | nil => exact phase
      | cons _ _ inner => exact inner
    simp only [List.length_cons,Nat.mul_succ] at room
    have arg : Eval p (ref d f.name c.arg) m (.loc (f.site d).loc) m := Eval.var (Local.bind sc)
    have step := spec.exchange (γ := γ) (i := ⟨.void,.prvalue,c.pos⟩) (k := .drop :: code) (vs := [])
      live ok ordinary (by omega) arg
    have begin : To p (.live (.exec (call d f.name c) :: code) [] m)
        (.live (.eval (exchange d f.name c) :: .drop :: code) [] m) := Segment.one rfl rfl
    apply begin.wp
    refine step [] Φ R ?_
    intro e mid ev
    unfold post
    iintro ⟨W,⟨%facts,H⟩,F⟩
    obtain ⟨rfl,rfl,effect,inside,valid⟩ := facts
    have delta : Changes m mid 9 (f.site d).writes := effect
    have tail := ih inside valid (delta.scopes.trans sc) (by rw [delta.size]; omega)
      (fun out ready final later => next out ready final (by
        rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
        exact delta.trans later))
    have drop : To p (.live (.drop :: code) [.unit] mid) (.live code [] mid) := Segment.one rfl rfl
    simp only [List.append_nil,resume]
    iapply drop.wp tail $$ [$W $H $F]

end Theseus.Library.RefArray.Caller
