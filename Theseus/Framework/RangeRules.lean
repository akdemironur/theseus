import Theseus.Framework.RangeFrame
import Theseus.Logic.IndexedLoop
import Theseus.Logic.Subscript
import Theseus.Logic.PreInc

/-! Symbolic execution for one mutable array and scalar locals. The
    auxiliary list always denotes the current owned range, including
    between writes to two indices in the same block. -/

noncomputable section
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Input where
  γ : GName
  caller : Memory
  base : Addr
  gen : Nat
  length : Nat
  valid : Range caller base length

abbrev PostState := Env → Nat → List Int → Prop

def Holds (c : Input) (ys : List Int) (store : Memory) :=
  iprop(heap c.γ store ∗ slice c.γ c.base c.gen ys)

def Values (c : Input) (store : Memory) (ys : List Int) : Prop :=
  ∀ j x, ys[j]? = some x → ∃ b, Slot store (advance c.base j) b c.gen .int .live (.num x)

/-- Read rules depend only on the relation between the visible store
and the data. A mutable slice supplies owned slots at the current
generation. A scalar view fixes the store to the caller. -/
structure ReadContext where
  caller : Memory
  base : Addr
  available : Memory → List Int → Prop

instance : Coe Input ReadContext := ⟨fun c => ⟨c.caller, c.base, Values c⟩⟩

def Read (p : Program) (c : ReadContext) (env : Env) (ys : List Int) (e : Expr) (v : Value) : Prop :=
  ∀ store cur n, Frame c.caller store cur c.base n env → c.available store ys →
    Eval p e cur v cur

def Runs (p : Program) (c : Input) (env : Env) (used : Nat) (ys : List Int)
    (ss : List Stmt) (Q : PostState) : Prop :=
  ∀ store cur R k vs w Φ, Frame c.caller store cur c.base used env →
    (∀ env' used' ys' store' cur', Q env' used' ys' →
      Frame c.caller store' cur' c.base used' env' →
      (Holds c ys' store' ∗ R ⊢ wp p (.live k vs cur') w Φ)) →
    (Holds c ys store ∗ R ⊢ wp p (.live (ss.map Instr.exec ++ k) vs cur) w Φ)

variable {p : Program} {c : Input} {env : Env} {ys : List Int} {e l r : Expr}
  {i h : Info} {x y z : Int} {n j : Nat} {v : Value} {id : String} {d : Binding}
  {store cur : Memory} {op : String} {Q : PostState} {ss body : List Stmt} {ds : List Binding}

theorem sliceValues {γ : GName} {a : Addr} {g : Nat} :
    heap γ store ∗ slice γ a g ys ⊢
      ⌜∀ j x, ys[j]? = some x → ∃ b, Slot store (advance a j) b g .int .live (.num x)⌝ := by
  repeat' (apply BIBase.Entails.trans _ pure_forall.mpr; apply forall_intro; intro)
  exact slice.lookup (by assumption)

theorem Holds.values : Holds c ys store ⊢ ⌜Values c store ys⌝ := sliceValues

section
variable {ctx : ReadContext}

theorem Read.localVar (hit : resolve env id = some d) (has : d.val = some v)
    (typed : Shape d.ty v) (readable : v ≠ .uninit) :
    Read p ctx env ys (.cast i "LValueToRValue" (.var h id)) v :=
  fun _ _ _ f _ => eval_read (Eval.var (f.lookup hit)) (f.slot hit has typed) readable

theorem Read.literal (ok : Theseus.literal i x = .num y) :
    Read p ctx env ys (.lit i x) (.num y) := by
  rw [← ok]
  exact fun _ _ _ _ _ => Eval.lit

theorem Read.int (raw : Theseus.literal i x = .num x) :
    Read p ctx env ys (.lit i x) (.num x) := Read.literal raw

theorem Read.binary (lhs : Read p ctx env ys l (.num x)) (rhs : Read p ctx env ys r (.num y))
    (order : binaryCode i op l r = [.eval l,.eval r,.binary i op false])
    (flat : callTree? (.binary i op l r) = none)
    (scalar : Scalar.region? p i op l r = none)
    (plain : isAssign op = false) (pair : (op == ",") = false)
    (safe : integerOp i.ty op x y = .ok (.num z)) :
    Read p ctx env ys (.binary i op l r) (.num z) := by
  intro _ cur n f h
  apply Eval.binary (lhs _ _ _ f h) (rhs _ _ _ f h) order flat scalar
  simp [binaryOp,plain,binaryValue,pair,safe,Bind.bind,Except.bind,Pure.pure,Except.pure]

end

theorem Values.atIndex (values : Values c store ys)
    (f : Frame c.caller store cur c.base n env) (read : ys[j]? = some x) :
    ∃ b, Slot store (advance c.base j) b c.gen .int .live (.num x) ∧
      Slot cur (advance c.base j) b c.gen .int .live (.num x) ∧ b.elements = none := by
  obtain ⟨b,cell⟩ := values _ _ read
  have actual := cell.transport (f.same _ f.within).symm f.runtimeNow
  refine ⟨b,cell,actual,?_⟩
  obtain ⟨b',hb,_,scalar,_⟩ := (f.range c.valid).allocated
  cases Option.some.inj (Option.some.inj (actual.present.symm.trans hb))
  exact scalar

theorem Read.atIndex (ptr : Read p c env ys l (.ptr c.base))
    (idx : Read p c env ys r (.num z)) (nonnegative : z = ↑j)
    (read : ys[j]? = some x) :
    Read p c env ys (.cast h "LValueToRValue" (.binary i "[]" l r)) (.num x) := by
  intro _ _ _ f vals
  subst z
  obtain ⟨_,_,slot,scalar⟩ := vals.atIndex f read
  exact eval_read (eval_subscript (ptr _ _ _ f vals) (idx _ _ _ f vals) slot scalar)
    slot (by intro h; cases h)

/- A private step preserves the caller's store. Prove it once on Frame,
   then compose it either with a finite execution or with an indexed WP. -/
section
variable {m : Memory} {a : Addr} {s : Stmt}

theorem Frame.initialize (f : Frame m store cur a n (ds::env))
    (room : m.blocks.size + n < 2^31)
    (plain : (match e with | .cleanup .. => false | _ => true) = true)
    (read : let reserved := Buffer.declare m cur ds env id n none
      Eval p e reserved (.num x) reserved) :
    ∃ out, Exec p (.decl ⟨id,.int,false⟩ e) cur out ∧
      Frame m store out a (n+1) ((⟨id,n,.int,some (.num x),false⟩::ds)::env) := by
  refine ⟨_,?_,f.declare id _⟩
  intro code stack
  refine To.step (u := .live (.eval e :: .initLocal e.info ⟨id,.int,false⟩
    ⟨m.blocks.size+n,0⟩ :: code) stack (Buffer.declare m cur ds env id n none)) ?_ rfl ?_
  · change [startLocal ⟨id,.int,false⟩ e code stack cur] = _
    cases e <;> first | contradiction | simp [startLocal,arrayType,f.reserve room]
  exact (read _ _).trans (Arguments.initInt (f.init id x))

/-- The effect must write the resolved slot, without touching any other cell. -/
theorem Frame.modify (f : Frame m store cur a n env) (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x))
    (effect : Eval p (.var h id) cur (.loc (d.addr m)) cur →
      Slot cur (d.addr m) d.block 0 d.ty .live (.num x) →
      Exec p s cur (put cur (d.addr m) d.block (.num y))) :
    ∃ out, Exec p s cur out ∧ Frame m store out a n (assign env d.pos (.num y)) := by
  have typed : Shape d.ty (.num x) := by rw [ty]; trivial
  have slot := f.slot hit old typed
  have eq := Except.ok.inj ((slot.write (.num y)).symm.trans (f.scalarWrite hit old typed _))
  exact ⟨_,effect (Eval.var (f.lookup hit)) slot,eq.symm ▸ f.save (List.mem_of_find?_eq_some hit) _⟩

theorem Frame.increase (f : Frame m store cur a n env) (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1)) :
    ∃ out, Exec p (.eval (.unary i "++" false (.var h id))) cur out ∧
      Frame m store out a n (assign env d.pos (.num (x+1))) :=
  f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.preinc loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))

theorem branchTo {yes no : Stmt} {k : Code} {vs : Stack} {path : Prop} [Decidable path]
    (guard : Eval p e cur (boolean (decide path)) cur) :
    To p (.live (.exec (.branch e yes no) :: k) vs cur)
      (.live (.exec (if path then yes else no) :: k) vs cur) := by
  refine To.step rfl rfl ((guard _ _).trans ?_)
  by_cases h : path
  · rw [decide_eq_true h, ite_eq_left h]
    exact To.choose (b := true) rfl
  · rw [decide_eq_false h, ite_eq_right h]
    exact To.choose (b := false) rfl

end

theorem Runs.done (post : Q env n ys) : Runs p c env n ys [] Q :=
  fun _ _ _ _ _ _ _ f next => next _ _ _ _ _ post f

theorem Runs.skip (rest : Runs p c env n ys ss Q) : Runs p c env n ys (.skip::ss) Q :=
  fun _ _ _ _ _ _ _ f next => To.wp (Exec.skip _ _) (rest _ _ _ _ _ _ _ f next)

theorem Runs.sequence (rest : Runs p c env n ys (body ++ ss) Q) :
    Runs p c env n ys (.seq body :: ss) Q := by
  intro store cur R k vs w Φ f next
  apply To.wp Arguments.seq
  simpa only [List.map_append,List.append_assoc] using! rest store cur R k vs w Φ f next

theorem Runs.block (run : Runs p c ([]::env) n ys body (fun env' n' ys' =>
    ∃ ds tail, env' = ds::tail ∧ Runs p c tail n' ys' ss Q)) :
    Runs p c env n ys (.block body :: ss) Q := by
  intro store cur R k vs w Φ f next
  apply To.wp Arguments.block
  apply run _ _ _ _ _ _ _ f.enter
  rintro _ _ _ _ _ ⟨ds,tail,rfl,rest⟩ f'
  exact To.wp (To.leave f'.noDtor) (rest _ _ _ _ _ _ _ f'.leave next)

theorem Runs.prepend {s : Stmt} {ρ : Env} {t : Nat}
    (step : ∀ store cur, Frame c.caller store cur c.base n env → Values c store ys →
      ∃ out, Exec p s cur out ∧ Frame c.caller store out c.base t ρ)
    (rest : Runs p c ρ t ys ss Q) : Runs p c env n ys (s :: ss) Q := by
  intro store cur R k vs w Φ f next
  apply Indexed.inspect Holds.values
  intro vals
  obtain ⟨_,path,g⟩ := step store cur f vals
  exact To.wp (path _ _) (rest _ _ _ _ _ _ _ g next)

/-- Reservation makes the name visible, but the cell cannot be read until
    after initialization. The premise excludes expressions that require a
    separate temporary scope. -/
theorem Runs.localInt (room : c.caller.blocks.size + n < 2^31)
    (plain : (match e with | .cleanup .. => false | _ => true) = true)
    (read : Read p c ((⟨id,n,.int,none,false⟩::ds)::env) ys e (.num x))
    (rest : Runs p c ((⟨id,n,.int,some (.num x),false⟩::ds)::env) (n+1) ys ss Q) :
    Runs p c (ds::env) n ys (.decl ⟨id,.int,false⟩ e :: ss) Q :=
  prepend (fun _ _ f vals => f.initialize room plain (read _ _ _ (f.declare id none) vals)) rest

theorem Runs.increase (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1))
    (rest : Runs p c (assign env d.pos (.num (x+1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "++" false (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.increase hit ty old result room) rest

theorem Runs.decrease (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x-1))
    (rest : Runs p c (assign env d.pos (.num (x-1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "--" false (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.dec (post := false) loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))) rest

theorem Runs.localWrite (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x))
    (rhs : Read p c env ys e (.num y))
    (rest : Runs p c (assign env d.pos (.num y)) n ys ss Q) :
    Runs p c env n ys (.eval (.binary i "=" (.var h id) e) :: ss) Q :=
  prepend (fun _ _ f vals => f.modify hit ty old fun loc slot =>
    Exec.discard (eval_assign (rhs _ _ _ f vals) loc slot)) rest

theorem Runs.write (rhs : Read p c env ys e (.num y))
    (ptr : Read p c env ys l (.ptr c.base)) (idx : Read p c env ys r (.num z))
    (nonnegative : z = ↑j) (index : ys[j]? = some x)
    (rest : Runs p c env n (ys.set j y) ss Q) :
    Runs p c env n ys (.eval (.binary i "=" (.binary h "[]" l r) e)::ss) Q := by
  intro store cur R k vs w Φ f next
  subst z
  apply Indexed.inspect Holds.values
  intro vals
  obtain ⟨b,visible,actual,scalar⟩ := vals.atIndex f index
  have lhs := eval_subscript (info := h) (ptr _ _ _ f vals) (idx _ _ _ f vals) actual scalar
  apply To.wp (Exec.discard (eval_assign (rhs _ _ _ f vals) lhs actual) _ _)
  refine BIBase.Entails.trans ?_ wp_update
  have tail := rest _ _ R k vs w Φ (f.write actual.present j y) next
  change Holds c (ys.set j y) (put store (advance c.base j) b (.num y)) ∗ R ⊢
    wp p (.live ((ss.map Instr.exec).append k) vs (put cur ⟨c.base.block,c.base.index+j⟩ b (.num y))) w Φ at tail
  unfold Holds at tail
  iintro ⟨H,F⟩
  unfold Holds
  imod slice.update index visible y $$ H with H
  imodintro
  iapply tail $$ [$H $F]

theorem Runs.branch {test : Expr} {yes no : Stmt} (path : Prop) [Decidable path]
    (guard : Read p c env ys test (boolean (decide path)))
    (positive : path → Runs p c env n ys (yes::ss) Q)
    (negative : ¬path → Runs p c env n ys (no::ss) Q) :
    Runs p c env n ys (.branch test yes no :: ss) Q := by
  intro store cur R k vs w Φ f next
  apply Indexed.inspect Holds.values
  intro vals
  apply To.wp (branchTo (guard _ _ _ f vals))
  split
  · exact positive (by assumption) _ _ _ _ _ _ _ f next
  · exact negative (by assumption) _ _ _ _ _ _ _ f next

abbrev Invariant := Nat → PostState

/-- An iteration inspects the current slice, chooses one branch, and restores
    the frame before testing again. The exit condition need not be minimal
    in the descent order. The induction principle supplies that order. -/
theorem Runs.iterate {α : Type} {test : Expr} {step : Stmt}
    (inv : α → PostState) (active : α → Prop) [DecidablePred active]
    (lt : α → α → Prop)
    (induct : ∀ x (P : α → Prop), (∀ a, (∀ b, lt b a → P b) → P a) → P x)
    (x : α) (start : inv x env n ys)
    (guard : ∀ a ρ t xs, inv a ρ t xs → Read p c ρ xs test (boolean (decide (active a))))
    (body : ∀ a ρ t xs, inv a ρ t xs → active a →
      Runs p c ρ t xs [step] (fun ρ' t' xs' => ∃ b, lt b a ∧ inv b ρ' t' xs'))
    (exit : ∀ a ρ t xs, inv a ρ t xs → ¬active a → Runs p c ρ t xs ss Q) :
    Runs p c env n ys (.loop test step .skip true :: ss) Q := by
  intro store cur R k vs w Φ f next
  let tail := ss.map Instr.exec ++ k
  apply To.wp (t := .live (loopTest test step .skip ++ tail) vs cur)
  · exact Segment.one rfl rfl
  induction x using induct generalizing store cur env n ys with
  | _ a ih =>
    apply Indexed.inspect Holds.values
    intro vals
    apply To.wp (guard _ _ _ _ start _ _ _ f vals _ _)
    by_cases go : active a
    · rw [decide_eq_true go]
      apply To.wp (To.choose (b := true) rfl)
      apply body _ _ _ _ start go _ _ R (.again test step .skip :: tail) _ _ _ f
      rintro _ _ _ _ cur' ⟨b,less,h⟩ f'
      apply To.wp _ (ih b less h _ _ f')
      exact To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs cur')
        rfl rfl (Exec.skip _ _)
    · rw [decide_eq_false go]
      exact To.wp (To.choose (b := false) rfl) (exit _ _ _ _ start go _ _ _ _ _ _ _ f next)

/-- A ranked invariant may inspect the processed range and private
    variables. The body can reduce its rank by more than one. It can
    also consume a different budget at different iterations. -/
theorem Runs.loop {test : Expr} {step : Stmt} (inv : Invariant) (rank : Nat)
    (start : inv rank env n ys)
    (guard : ∀ rank ρ t xs, inv rank ρ t xs →
      Read p c ρ xs test (boolean (decide (0 < rank))))
    (body : ∀ rank ρ t xs, inv rank ρ t xs → 0 < rank →
      Runs p c ρ t xs [step] (fun ρ' t' xs' => ∃ rank', rank' < rank ∧ inv rank' ρ' t' xs'))
    (exit : ∀ ρ t xs, inv 0 ρ t xs → Runs p c ρ t xs ss Q) :
    Runs p c env n ys (.loop test step .skip true :: ss) Q := by
  refine Runs.iterate inv (0 < ·) (· < ·) (fun r P => Nat.strongRecOn (motive := P) r)
    rank start guard body ?_
  intro r ρ t xs h stop
  exact exit ρ t xs (Nat.eq_zero_of_not_pos stop ▸ h)

end Theseus.Framework.Buffer
