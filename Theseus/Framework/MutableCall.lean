import Theseus.Framework.ScalarCall

/-! A relational call rule for a mutable integer slice. The body proof
    tracks writes in the indexed heap and in the physical memory. The
    return expression is read before the locals and parameters retire. -/

noncomputable section
namespace Theseus.Framework.Buffer.Mutable
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Post := List Int → Int → List Int → Value → Prop

/-- The caller gets the same range of permissions, with its new contents.
    Even an empty slice requires an allocated range. All argument reads
    preserve memory, so every modeled argument order is covered. -/
def Contract (p : Program) (fn : String) (layout : Scalar.Layout Int)
    (domain : List Int → Int → Prop) (cost : Nat) (post : Post) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (key : Int)
    (i : Info) (exprs : List Expr),
    List.Forall₂ (fun e v => Eval p e m v m) exprs ((layout a xs.length key).map Scalar.Arg.value) →
    Range m a xs.length → domain xs key → m.blocks.size + cost ≤ 2^31 →
    Expression γ p (.call i fn exprs) m (slice γ a g xs)
      (fun exit out ev => iprop(∃ ys v, ⌜exit = .value v ∧ post xs key ys v ∧
        (v = .unit ∨ ∃ z, v = .num z ∧ Fits z) ∧ ys.length = xs.length ∧ ev = [] ∧
        Footprint m out a cost⌝ ∗ slice γ a g ys))

def Returns (p : Program) (c : Input) (xs : List Int) (key : Int) (cost : Nat)
    (post : Post) (ret : Option Expr) (ρ : Env) (used : Nat) (ys : List Int) : Prop :=
  ∃ ds ps, ρ = [ds,ps] ∧ used = cost ∧ ys.length = xs.length ∧
    match ret with
    | none => post xs key ys .unit
    | some e => ∃ z, Read p c ρ ys e (.num z) ∧ Fits z ∧ post xs key ys (.num z)

/-- Void calls fall through. Integer calls require a final return in
    the selected block. Both start with an empty scope over the parameters. -/
def Body (p : Program) (c : Input) (xs : List Int) (key : Int) (args : List Scalar.Arg)
    (cost : Nat) (post : Post) (ty : Ty) (s : Stmt) : Prop :=
  match ty, s with
  | .void, .block ss =>
    Runs p c ([] :: Scalar.env args) args.length xs ss (Returns p c xs key cost post none)
  | .int, .block ss =>
    match ss.getLast? with
    | some (.ret (some e)) =>
      Runs p c ([] :: Scalar.env args) args.length xs ss.dropLast
        (Returns p c xs key cost post (some e))
    | _ => False
  | _, _ => False

variable {p : Program} {c : Input} {xs ys : List Int} {key z : Int} {cost : Nat}
  {post : Post} {ds ps : List Binding} {e : Expr} {args : List Scalar.Arg}
  {m store cur : Memory} {a : Addr} {k : Code} {vs : Stack} {ty : Ty} {s : Stmt}

theorem Runs.returnInt (read : Read p c [ds,ps] ys e (.num z)) (fits : Fits z)
    (len : ys.length = xs.length) (ok : post xs key ys (.num z)) :
    Runs p c [ds,ps] cost ys [] (Returns p c xs key cost post (some e)) :=
  Runs.done ⟨_,_,rfl,rfl,len,z,read,fits,ok⟩

theorem Runs.returnVoid (len : ys.length = xs.length) (ok : post xs key ys .unit) :
    Runs p c [ds,ps] cost ys [] (Returns p c xs key cost post none) :=
  Runs.done ⟨_,_,rfl,rfl,len,ok⟩

private theorem Body.supported (body : Body p c xs key args cost post ty s) :
    ty = .int ∨ ty = .void := by
  unfold Body at body
  split at body
  · exact .inr rfl
  · exact .inl rfl
  · contradiction

/-- Scalar.invoke handles integer calls. For a void result use the same
    argument binding lemma, retaining the actual endCall instruction. -/
theorem invoke (d : Definition p) (actual : List Scalar.Arg)
    (params : d.fn.params = actual.map Scalar.Arg.param)
    (result : d.fn.result = .int ∨ d.fn.result = .void)
    (direct : isVirtual d.key = false)
    (plain : actual.head?.map (fun x => x.param.id) ≠ some "this")
    (start : Frame m m m a 0 []) (room : m.blocks.size + actual.length ≤ 2^31)
    {info : Info} {order : List Nat} {stack : Stack}
    (gathered : gather order stack = (actual.map Scalar.Arg.value,vs)) :
    ∃ out, Frame m m out a actual.length (Scalar.env actual) ∧
      To p (.live (.invoke info d.key order :: k) stack m)
        (.live (.exec d.fn.body :: .endCall d.key d.fn.result :: barrier d.fn.nonThrowing k)
          vs out) := by
  rcases result with int | void
  · rw [int]
    exact Scalar.invoke d actual params int direct plain start room gathered
  obtain ⟨out,f,called⟩ := Scalar.bindAll actual start.enter room
  rw [Nat.zero_add] at f
  refine ⟨out,f,Segment.one ?_ rfl⟩
  have free : isMethod p d.key = false := by
    simp only [isMethod,direct,d.found]
    cases hd : d.fn
    rw [hd] at params
    simp only at params
    subst_vars
    cases actual with
    | nil => rfl
    | cons x _ =>
      have hx : x.param.id ≠ "this" := fun h => plain (congrArg some h)
      simp [hx]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,start.runtime]
  change [(dispatch p (.invoke info d.key order) k stack m).2] = _
  simp only [dispatch,direct,Bool.false_eq_true,ite_false,Theseus.invoke,gathered,free]
  cases actual with
  | nil =>
    change Except.ok m.enter = Except.ok out at called
    cases called
    simp [enterFunction,d.found,runtime,params,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  | cons x _ =>
    have hx : x.param.id ≠ "this" := fun h => plain (congrArg some h)
    simp only [List.map_cons,List.zip_cons_cons,List.foldlM_cons,Bind.bind,Except.bind] at called
    simp [enterFunction,d.found,runtime,params,hx,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [called]
    rfl

/-- Evaluate against the final contents and then leave both scopes. -/
theorem Body.finish (body : Body p c xs key args cost post ty s)
    {name : String} (notMain : name ≠ "main") {nt : Bool}
    {R : Assertion} {w : Word} {Φ : Logic.Post}
    (entry : Frame c.caller store cur c.base args.length (Scalar.env args))
    (next : ∀ ys v store' out, post xs key ys v →
      (v = .unit ∨ ∃ z, v = .num z ∧ Fits z) → ys.length = xs.length →
      Frame c.caller store' out c.base cost [] →
      (Holds c ys store' ∗ R ⊢ wp p (.live k (v :: vs) out) w Φ)) :
    Holds c xs store ∗ R ⊢ wp p (.live (.exec s :: .endCall name ty :: barrier nt k) vs cur) w Φ := by
  unfold Body at body
  split at body
  · apply To.wp Arguments.block
    apply body _ _ _ _ _ _ _ entry.enter
    rintro _ _ ys store' mid ⟨_,_,rfl,rfl,len,ok⟩ f
    apply To.wp (To.leave f.noDtor)
    apply To.wp (Buffer.leave f.leave notMain _)
    exact next ys .unit _ _ ok (.inl rfl) len f.leave.leave
  · split at body
    next e last =>
      obtain ⟨ss,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp only [List.dropLast_concat] at body
      apply To.wp Arguments.block
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
      apply body _ _ _ _ _ _ _ entry.enter
      rintro _ _ ys store' mid ⟨_,_,rfl,rfl,len,z,read,fits,ok⟩ f
      apply Indexed.inspect Holds.values
      intro vals
      apply To.wp (Arguments.ret (read _ _ _ f vals))
      apply To.wp (Arguments.jumpScope f.noDtor)
      apply To.wp (t := .live (.leave :: barrier nt k) (.num z :: vs) mid.leave)
        (Segment.one rfl rfl)
      apply To.wp (To.leave f.leave.noDtor)
      have done := next ys (.num z) _ _ ok (.inr ⟨_,rfl,fits⟩) len f.leave.leave
      cases nt
      · exact done
      · exact To.wp (Segment.one rfl rfl) done
    next => contradiction
  · contradiction

theorem implement (d : Definition p) (direct : isVirtual d.key = false) (notMain : d.key ≠ "main")
    {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    (checked : ∀ (c : Input) (xs : List Int) (key : Int), c.length = xs.length →
      domain xs key → c.caller.blocks.size + cost ≤ 2^31 →
      let actual := layout c.base xs.length key
      d.fn.params = actual.map Scalar.Arg.param ∧
      actual.head?.map (fun x => x.param.id) ≠ some "this" ∧
      actual.length ≤ cost ∧ Body p c xs key actual cost post d.fn.result d.fn.body) :
    Contract p d.key layout domain cost post := by
  intro γ m a g xs key i exprs reads range valid room k vs hist Φ R next
  let c : Input := ⟨γ,m,a,g,xs.length,range⟩
  obtain ⟨params,plain,base,body⟩ := checked c xs key rfl valid room
  apply wp_call_args reads
  intro order stack gathered
  obtain ⟨_,entry,path⟩ := invoke (info := i) (k := k) d _ params body.supported direct plain
    (Frame.start range) (Nat.le_trans (Nat.add_le_add_left base _) room) gathered
  apply To.wp path
  refine BIBase.Entails.trans sep_assoc.mpr ?_
  apply body.finish notMain entry
  intro ys v store out ok result len frame
  have auth : heap γ store ⊢ heap γ out := frame.restore
  have resume := next (.value v) out []
  simp only [Logic.resume,List.append_nil] at resume
  change (heap γ store ∗ slice γ a g ys) ∗ R ⊢ _
  iintro ⟨⟨W,X⟩,F⟩
  ihave W := auth $$ W
  iapply resume
  iframe W F
  iapply exists_intro ys
  iapply exists_intro v
  iframe X
  ipureintro
  exact ⟨rfl,ok,result,len,trivial,frame.visible⟩

end Theseus.Framework.Buffer.Mutable
