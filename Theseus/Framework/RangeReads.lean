import Theseus.Framework.RangeLocals

/-! Pure observations in a client. Availability follows from actual
    indexed ownership. Every source-level evaluation plan is checked. -/

noncomputable section
namespace Theseus.Framework.Buffer.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {ds : Ledger} {d : Object} {γ : GName}
  {xs : List Int} {id key : String} {b : Block} {answer x y z : Int} {e l r : Expr}
  {n i : Nat} {info lhs rhs : Info} {op : String} {ss : List Stmt}

def Known (m : Memory) (ds : Ledger) : Prop :=
  ∀ d ∈ ds, ∀ (i : Nat) x, d.data[i]? = some x →
    ∃ b, Slot m ⟨d.slot,i⟩ b 0 .int .live (.num x)

theorem known : heap γ m ∗ Holdings γ ds ⊢ ⌜Known m ds⌝ := by
  unfold Known
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro d
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro mem
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro i
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro x
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro eq
  induction mem with
  | head =>
    rw [Holdings,Tokens]
    have lookup := slice.lookup (γ := γ) (m := m) (a := ⟨d.slot,0⟩) (g := 0) eq
    simp only [advance,Nat.zero_add] at lookup
    iintro ⟨W,⟨_,X⟩,_⟩
    iapply lookup $$ [$W $X]
  | tail _ _ ih =>
    rw [Holdings]
    iintro ⟨W,_,F⟩
    iapply ih $$ [$W $F]

def Observe (p : Program) (id : String) (ds : Ledger) (xs : List Int)
    (e : Expr) (x : Int) : Prop :=
  ∀ m n, Ready m id ds xs n → Known m (table id ds xs) → Eval p e m (.num x) m

def Lookup (id : String) (ds : Ledger) (xs : List Int) (key : String) (j : Nat) :=
  (lexical (table id ds xs)).names.lookup key = some ⟨j,0⟩

theorem Observe.literal (correct : Theseus.literal info x = .num x) :
    Observe p id ds xs (.lit info x) x := by
  intro m _ _ _
  rw [← correct]
  exact Eval.lit

theorem Observe.localVar (found : ds.find? (fun d => key == d.id) = some d)
    (name : Lookup id ds xs key d.slot) (value : d.data[0]? = some x) :
    Observe p id ds xs (.cast info "LValueToRValue" (.var lhs key)) x := by
  intro m n ready owns
  obtain ⟨b,hb⟩ := owns d (List.mem_append_left _ (List.mem_of_find?_eq_some found)) 0 _ value
  exact eval_read (Eval.var (ready.lookup name)) hb (by intro h; cases h)

theorem Ready.decay (ready : Ready m id ds xs n) (name : Lookup id ds xs id (home id))
    (pos : 0 < xs.length) (ty : info.ty = .ptr .int) :
    Eval p (.cast info "ArrayToPointerDecay" (.var lhs id)) m (.ptr ⟨home id,0⟩) m := by
  obtain ⟨b,hb,_,len,_,site⟩ := ready.block
  have nz : home id ≠ 0 := Nat.one_ne_zero
  refine Eval.cast (Eval.var (ready.lookup name)) (by decide) ?_
  rw [ty]
  change m.address (.loc ⟨home id,0⟩) = _
  simp [Memory.address,Memory.element,Memory.storageAt,nz,hb,len,pos,site,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Observe.cell {a : Info}
    (name : Lookup id ds xs id (home id)) (ty : rhs.ty = .ptr .int)
    (index : Observe p id ds xs e x) (offset : x = ↑i) (hit : xs[i]? = some z) :
    Observe p id ds xs (.cast info "LValueToRValue"
      (.binary a "[]" (.cast rhs "ArrayToPointerDecay" (.var lhs id)) e)) z := by
  intro m n ready owns
  subst x
  obtain ⟨b,cell⟩ := owns ⟨id,home id,xs⟩ (by simp [table]) _ _ hit
  obtain ⟨c,hc,_,_,els,_⟩ := ready.block
  cases Option.some.inj (Option.some.inj (hc.symm.trans cell.present))
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have atCell : Slot m ⟨home id,0+i⟩ b 0 .int .live (.num z) := by simpa using cell
  have addr := eval_subscript (p := p) (info := a)
    (ready.decay (lhs := lhs) name (by omega) ty) (index _ _ ready owns) atCell els
  simp only [Nat.zero_add] at addr
  exact eval_read addr cell (by intro h; cases h)

theorem Observe.binary (left : Observe p id ds xs l x) (right : Observe p id ds xs r y)
    (order : binaryCode info op l r = [.eval l,.eval r,.binary info op false])
    (flat : callTree? (.binary info op l r) = none)
    (scalarOp : Scalar.region? p info op l r = none)
    (plain : isAssign op = false) (pair : (op == ",") = false)
    (safe : integerOp info.ty op x y = .ok (.num z)) :
    Observe p id ds xs (.binary info op l r) z := by
  intro m n ready owns
  apply Eval.binary (left _ _ ready owns) (right _ _ ready owns) order flat scalarOp
  simp [binaryOp,plain,binaryValue,pair,safe,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Observe.orFalse (left : Observe p id ds xs l 0) (right : Observe p id ds xs r 0) :
    Observe p id ds xs (.binary info "||" l r) 0 := by
  intro m n ready owns k vs
  refine To.step (u := .live (.eval l ::
    .choose info [.push (.num 1)] [.eval r] :: k) vs m) rfl rfl ?_
  exact (left _ _ ready owns _ _).trans (To.step rfl rfl (right _ _ ready owns _ _))

theorem ClientPlan.guard {fail : Stmt} (test : Observe p id ds xs e 0)
    (rest : ClientPlan p id ds xs n ss answer) :
    ClientPlan p id ds xs n (.branch e fail .skip :: ss) answer := by
  intro γ m ready
  change _ ⊢ wp p (.live (.exec (.branch e fail .skip) :: code ss) [] m) [] _
  have get : heap γ m ∗ Owned γ id ds xs ⊢ ⌜Known m (table id ds xs)⌝ :=
    BIBase.Entails.trans (sep_mono_right Ownership) known
  iintro H
  ihave %owns := get $$ H
  have path : Exec p (.branch e fail .skip) m m := by
    intro k vs
    refine To.step (u := .live (.eval e :: .choose e.info [.exec fail] [.exec .skip] :: k) vs m)
      rfl rfl ?_
    exact (test _ _ ready owns _ _).trans (To.step rfl rfl (Exec.skip k vs))
  iapply (path (code ss) []).wp (rest _ _ ready) $$ H

theorem ClientPlan.finish (read : Observe p id ds xs e x) (post : x = answer) :
    ClientPlan p id ds xs n [.ret (some e)] answer := by
  intro γ m ready
  subst answer
  refine BIBase.Entails.trans (sep_mono_right Ownership) ?_
  iintro H
  ihave %owns := known $$ H
  iapply Caller.finish ready.scope (read _ _ ready owns) $$ H

end Theseus.Framework.Buffer.Caller
