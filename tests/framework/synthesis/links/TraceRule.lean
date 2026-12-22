import TraceBuffer

/-! A range traversal whose selected stores are accumulated on the very
prefix used by the program proof. The traversal index, full array image,
rank, environment, spent slots and script all use a common loop state. -/
noncomputable section
namespace Theseus.Tests.TraceBuffer
open Framework Framework.Buffer Framework.Physical Logic Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {p : Program} {c : Input} {env : Env} {ys : List Int}
  {test : Expr} {step : Stmt} {n : Nat} {Q : Post} {ss : List Stmt}
  {tr : List Atom} {d : Definition p}

def Next (ann : Buffer.Loop α) (done : α → List Atom) (env : Env) (s : α) : Post :=
  fun ρ n ys tr => ∃ t, ann.valid t ∧ ann.rank t < ann.rank s ∧
    ρ = fill (ann.locals t) env ∧ n = ann.slots t ∧ ys = ann.data t ∧ tr = done t

theorem Run.loop (pos : Position d) (ann : Buffer.Loop α) (done : α → List Atom) (start : α)
    (anchor : pos.statement = .loop test step .skip true)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (trace : tr = done start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Run p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) (done s) [step]
        (Next ann done env s))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Run p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) (done s) ss Q) :
    Run p c env n ys tr (pos.statement :: ss) Q := by
  rw [anchor]
  intro store cur R k vs w Φ f edits next
  let tail := ss.map Instr.exec ++ k
  apply To.wp (t := .live (loopTest test step .skip ++ tail) vs cur)
  · exact Segment.one rfl rfl
  have go (rank : Nat) : ∀ s, ann.valid s → ann.rank s = rank → ∀ data active,
      Buffer.Frame c.caller data active c.base (ann.slots s) (fill (ann.locals s) env) →
      Edits c.caller data (done s) →
      (Holds c (ann.data s) data ∗ R ⊢
        wp p (.live (loopTest test step .skip ++ tail) vs active) w Φ) := by
    induction rank using Nat.strongRecOn with
    | ind rank ih =>
      intro s valid eq data active frame prefixRun
      apply Indexed.inspect Holds.values
      intro vals
      have check := guard s valid _ _ _ frame vals
      rw [eq] at check
      apply To.wp (check _ _)
      cases rank with
      | zero =>
        exact To.wp (To.choose (b := false) rfl) (exit s valid eq _ _ _ _ _ _ _ frame prefixRun next)
      | succ r =>
        have pos : 0 < ann.rank s := by omega
        apply To.wp (To.choose (b := true) rfl)
        apply body s valid pos _ _ _ (.again test step .skip :: tail) _ _ _ frame prefixRun
        rintro ρ t xs ops data' active' ⟨u,ok,less,rfl,rfl,rfl,rfl⟩ frame' prefixRun'
        apply To.wp _ (ih (ann.rank u) (by omega) u ok rfl _ _ frame' prefixRun')
        refine To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs active')
          rfl rfl ?_
        exact Exec.skip _ _
  rw [content]
  exact go _ start initial rfl store cur (by rw [← cost,← locals]; exact f)
    (by rw [← trace]; exact edits)

abbrev Schedule := Input → List Int → List Atom

def Body (d : Definition p) (data len : String) (domain : List Int → Prop)
    (cost : Nat → Nat) (update : List Int → List Int) (schedule : Schedule) : Prop :=
  ∀ (c : Input) (xs : List Int), c.length = xs.length → domain xs →
    c.caller.blocks.size + cost xs.length ≤ 2^31 →
    Run p c (args data len c.base xs.length) 2 xs [.spend 0] [d.fn.body]
      (fun ρ used ys ops => (∃ ds, ρ = [ds]) ∧ used = cost xs.length ∧
        ys = update xs ∧ ops = schedule c xs)

def Contract (p : Program) (fn : String) (domain : List Int → Prop)
    (cost : Nat → Nat) (update : List Int → List Int) (schedule : Schedule) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    ∀ r : Range m a xs.length, domain xs → m.blocks.size + cost xs.length ≤ 2^31 →
    Expression γ p (.call i fn [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Footprint m out a (cost xs.length) ∧
        Edits m out (schedule ⟨γ,m,a,g,xs.length,r⟩ xs ++ [.spend (cost xs.length)])⌝ ∗
        slice γ a g (update xs)))

theorem implement (d : Definition p) {data len : String}
    (ps : d.fn.params = [⟨data,.ptr .int,false⟩,⟨len,.int,false⟩])
    (result : d.fn.result = .void) (direct : isVirtual d.key = false)
    (plain : data ≠ "this") (notMain : d.key ≠ "main")
    {domain : List Int → Prop} {cost : Nat → Nat} {update : List Int → List Int} {schedule : Schedule}
    (base : ∀ xs, domain xs → 2 ≤ cost xs.length)
    (body : Body d data len domain cost update schedule) :
    Contract p d.key domain cost update schedule := by
  intro γ m a g xs i arg length ptr sz r valid room k vs hist Φ R next
  have entry : Buffer.Frame m m (withArgs m data len a xs.length) a 2 (args data len a xs.length) := by
    have first : Buffer.Frame m m (withData m data a) a 1 [[argData data a]] :=
      (Buffer.Frame.start r).enter.allocate rfl
    exact first.allocate rfl
  apply wp_call2 ptr sz
  intro order stack gathered
  have min := base xs valid
  apply To.wp (Buffer.invoke d ps result direct plain (by omega) r gathered)
  let c : Input := ⟨γ,m,a,g,xs.length,r⟩
  refine BIBase.Entails.trans sep_assoc.mpr ?_
  have start : Edits m m [.spend 0] := .spend m 0
  apply body c xs rfl valid room _ _ R (.endCall d.key .void :: barrier d.fn.nonThrowing k)
    vs hist Φ entry start
  rintro ρ used ys log store cur ⟨⟨ds,rfl⟩,rfl,rfl,rfl⟩ f edits
  apply To.wp (Buffer.leave f notMain _)
  have endTrace := retire f.leave edits
  have auth : heap γ store ⊢ heap γ cur.leave := f.leave.restore
  have resume := next (.value .unit) cur.leave []
  simp only [Logic.resume,List.append_nil] at resume
  change (heap γ store ∗ slice γ a g (update xs)) ∗ R ⊢ _
  iintro ⟨⟨W,X⟩,F⟩
  ihave W := auth $$ W
  iapply resume
  iframe
  ipureintro
  exact ⟨trivial,trivial,f.leave.visible,endTrace⟩

theorem forget {fn : String} {domain : List Int → Prop} {cost : Nat → Nat}
    {update : List Int → List Int} {schedule : Schedule}
    (proof : Contract p fn domain cost update schedule) :
    Buffer.Contract p fn domain cost update := by
  intro γ m a g xs i arg len ptr sz r valid room k vs
  apply Rule.consequence (proof γ m a g xs i arg len ptr sz r valid room k vs) (.rfl)
  intro e out ev
  iintro ⟨%h,X⟩
  iframe
  ipureintro
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end Theseus.Tests.TraceBuffer
