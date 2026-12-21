import Theseus.Framework.RangeMode

/-! Read-only integer views. Every intermediate state has the *same*
    caller prefix. Only private bindings may change. An empty view
    requires no allocation at the pointer and may start at null. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

structure View where
  caller : Memory
  base : Addr
  xs : List Int
  runtime : caller.constantFloor = none
  within : base.block < caller.blocks.size
  live : ∀ j x, xs[j]? = some x →
    ∃ b g, Slot caller (advance base j) b g .int .live (.num x) ∧ b.elements = none

abbrev StateAt (c : View) (cur : Memory) (n : Nat) (ρ : Env) :=
  Frame c.caller c.caller cur c.base n ρ

theorem View.start (c : View) : StateAt c c.caller 0 [] :=
  ⟨⟨rfl,rfl,.nil,by simp,by intros; omega⟩,c.within,
    c.runtime,c.runtime,rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun b _ => ⟨b.cells,by assumption⟩⟩

def Reads (p : Program) (c : View) (ρ : Env) (e : Expr) (v : Value) : Prop :=
  ∀ cur n, StateAt c cur n ρ → Eval p e cur v cur

/-- A finite, silent segment for every continuation and operand stack. -/
def Run (p : Program) (c : View) (ρ : Env) (n : Nat) (ss : List Stmt)
    (Q : Env → Nat → Prop) : Prop :=
  ∀ cur k vs, StateAt c cur n ρ →
    ∃ out ρ' t, Q ρ' t ∧ StateAt c out t ρ' ∧
      To p (.live (ss.map Instr.exec ++ k) vs cur) (.live k vs out)

variable {p : Program} {c : View} {ρ : Env} {e l r : Expr} {i h : Info}
  {x y z : Int} {n j : Nat} {v : Value} {id op : String} {d : Binding}
  {Q : Env → Nat → Prop} {ss body : List Stmt} {ds : List Binding}

theorem Reads.localVar (hit : resolve ρ id = some d) (has : d.val = some v)
    (typed : Shape d.ty v) (readable : v ≠ .uninit) :
    Reads p c ρ (.cast i "LValueToRValue" (.var h id)) v :=
  fun _ _ f => eval_read (Eval.var (f.lookup hit)) (f.slot hit has typed) readable

theorem Reads.int (raw : Theseus.literal i x = .num x) :
    Reads p c ρ (.lit i x) (.num x) := by
  rw [← raw]
  exact fun _ _ _ => Eval.lit

theorem Reads.binary (lhs : Reads p c ρ l (.num x)) (rhs : Reads p c ρ r (.num y))
    (order : binaryCode i op l r = [.eval l,.eval r,.binary i op false])
    (flat : callTree? (.binary i op l r) = none)
    (scalar : Theseus.Scalar.region? p i op l r = none)
    (plain : isAssign op = false) (pair : (op == ",") = false)
    (safe : integerOp i.ty op x y = .ok (.num z)) :
    Reads p c ρ (.binary i op l r) (.num z) := by
  intro _ _ f
  apply Eval.binary (lhs _ _ f) (rhs _ _ f) order flat scalar
  simp [binaryOp,plain,binaryValue,pair,safe,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Reads.atIndex (ptr : Reads p c ρ l (.ptr c.base))
    (idx : Reads p c ρ r (.num z)) (nonnegative : z = ↑j) (read : c.xs[j]? = some x) :
    Reads p c ρ (.cast h "LValueToRValue" (.binary i "[]" l r)) (.num x) := by
  intro _ _ f
  subst z
  obtain ⟨_,_,slot,scalar⟩ := c.live j x read
  have actual := slot.transport (f.same _ f.within).symm f.runtimeNow
  exact eval_read (eval_subscript (ptr _ _ f) (idx _ _ f) actual scalar)
    actual (by intro h; cases h)

theorem equal {P : Prop} [Decidable P] {t : Ty} (eq : x = y ↔ P) :
    integerOp t "==" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (x == y)) = _
  rw [show (x == y) = decide P from Bool.eq_iff_iff.mpr (by simp [eq])]

theorem Run.done (post : Q ρ n) : Run p c ρ n [] Q :=
  fun _ _ _ f => ⟨_,_,_,post,f,.refl⟩

theorem Run.skip (rest : Run p c ρ n ss Q) : Run p c ρ n (.skip::ss) Q := by
  intro cur k vs f
  obtain ⟨_,_,_,q,g,t⟩ := rest cur k vs f
  exact ⟨_,_,_,q,g,(Exec.skip _ _).trans t⟩

theorem Run.sequence (rest : Run p c ρ n (body ++ ss) Q) :
    Run p c ρ n (.seq body :: ss) Q := by
  intro cur k vs f
  obtain ⟨_,_,_,q,g,t⟩ := rest cur k vs f
  simp only [List.map_append,List.append_assoc] at t
  exact ⟨_,_,_,q,g,Arguments.seq.trans t⟩

theorem Run.block (run : Run p c ([]::ρ) n body (fun ρ' t =>
    ∃ ds tail, ρ' = ds::tail ∧ Run p c tail t ss Q)) :
    Run p c ρ n (.block body :: ss) Q := by
  intro cur k vs f
  obtain ⟨mid,_,_,⟨_,_,rfl,rest⟩,g,t⟩ := run _ (.leave :: (ss.map Instr.exec ++ k)) vs f.enter
  obtain ⟨_,_,_,q,g',t'⟩ := rest mid.leave k vs g.leave
  exact ⟨_,_,_,q,g',Arguments.block.trans (t.trans ((To.leave g.noDtor).trans t'))⟩

theorem Run.close (rest : Run p c ρ n ss Q) :
    Run p c (ds::ρ) n [] (fun ρ' n' => ∃ ds tail, ρ' = ds::tail ∧ Run p c tail n' ss Q) :=
  Run.done ⟨_,_,rfl,rest⟩

theorem Run.prepend {s : Stmt} {ρ' : Env} {t : Nat}
    (step : ∀ cur, StateAt c cur n ρ → ∃ out, Exec p s cur out ∧ StateAt c out t ρ')
    (rest : Run p c ρ' t ss Q) : Run p c ρ n (s :: ss) Q := by
  intro cur k vs f
  obtain ⟨_,path,g⟩ := step cur f
  obtain ⟨_,_,_,q,g',t'⟩ := rest _ k vs g
  exact ⟨_,_,_,q,g',(path _ _).trans t'⟩

theorem Run.localInt (room : c.caller.blocks.size + n < 2^31)
    (plain : (match e with | .cleanup .. => false | _ => true) = true)
    (read : Reads p c ((⟨id,n,.int,none,false⟩::ds)::ρ) e (.num x))
    (rest : Run p c ((⟨id,n,.int,some (.num x),false⟩::ds)::ρ) (n+1) ss Q) :
    Run p c (ds::ρ) n (.decl ⟨id,.int,false⟩ e :: ss) Q := by
  refine prepend ?_ rest
  intro cur f
  refine ⟨_,?_,f.declare id _⟩
  intro code stack
  refine To.step (u := .live (.eval e :: .initLocal e.info ⟨id,.int,false⟩
    ⟨c.caller.blocks.size+n,0⟩ :: code) stack (declare c.caller cur ds ρ id n none)) ?_ rfl ?_
  · change [startLocal ⟨id,.int,false⟩ e code stack cur] = _
    cases e <;> first | contradiction | simp [startLocal,arrayType,f.reserve room]
  exact (read _ _ (f.declare id none) _ _).trans (Arguments.initInt (f.init id x))

theorem Run.increase (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1))
    (rest : Run p c (assign ρ d.pos (.num (x+1))) n ss Q) :
    Run p c ρ n (.eval (.unary i "++" false (.var h id)) :: ss) Q := by
  refine prepend ?_ rest
  intro cur f
  have typed : Shape d.ty (.num x) := by rw [ty]; trivial
  have slot := f.slot hit old typed
  exact ⟨_,Exec.discard (Eval.preinc (Eval.var (f.lookup hit)) result slot.modifiable
    (slot.load (by intro h; cases h)) room (f.scalarWrite hit old typed _)),
    f.save (List.mem_of_find?_eq_some hit) _⟩

theorem Run.localWrite (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x))
    (rhs : Reads p c ρ e (.num y))
    (rest : Run p c (assign ρ d.pos (.num y)) n ss Q) :
    Run p c ρ n (.eval (.binary i "=" (.var h id) e) :: ss) Q := by
  refine prepend ?_ rest
  intro cur f
  have typed : Shape d.ty (.num x) := by rw [ty]; trivial
  have slot := f.slot hit old typed
  have eq := Except.ok.inj ((slot.write (.num y)).symm.trans (f.scalarWrite hit old typed _))
  refine ⟨_,?_,f.save (List.mem_of_find?_eq_some hit) _⟩
  rw [← eq]
  exact Exec.discard (eval_assign (rhs _ _ f) (Eval.var (f.lookup hit)) slot)

theorem Run.branch {test : Expr} {yes no : Stmt} (path : Prop) [Decidable path]
    (guard : Reads p c ρ test (boolean (decide path)))
    (positive : path → Run p c ρ n (yes::ss) Q)
    (negative : ¬path → Run p c ρ n (no::ss) Q) :
    Run p c ρ n (.branch test yes no :: ss) Q := by
  intro cur k vs f
  have t : To p (.live (.exec (.branch test yes no) :: (ss.map Instr.exec ++ k)) vs cur)
      (.live (.choose test.info [.exec yes] [.exec no] :: (ss.map Instr.exec ++ k))
        (boolean (decide path) :: vs) cur) :=
    To.step rfl rfl (guard _ _ f _ _)
  by_cases h : path
  · obtain ⟨_,_,_,q,g,u⟩ := positive h cur k vs f
    rw [decide_eq_true h] at t
    refine ⟨_,_,_,q,g,t.trans ?_⟩
    exact (To.choose (b := true) rfl).trans u
  · obtain ⟨_,_,_,q,g,u⟩ := negative h cur k vs f
    rw [decide_eq_false h] at t
    refine ⟨_,_,_,q,g,t.trans ?_⟩
    exact (To.choose (b := false) rfl).trans u

/-- Integer bindings are listed nearest first, with pointer bindings
    skipped. The read-only data is fixed by the enclosing view. -/
structure Loop (α : Type) where
  valid : α → Prop
  locals : α → List Int
  slots : α → Nat
  rank : α → Nat

theorem Run.loop {α : Type} {test : Expr} {step : Stmt}
    (ann : Loop α) (start : α) (initial : ann.valid start)
    (locals : ρ = fill (ann.locals start) ρ) (cost : n = ann.slots start)
    (guard : ∀ s, ann.valid s → Reads p c (fill (ann.locals s) ρ)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) [step]
        (fun ρ' t => ∃ u, ann.valid u ∧ ann.rank u < ann.rank s ∧
          ρ' = fill (ann.locals u) ρ ∧ t = ann.slots u))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) ss Q) :
    Run p c ρ n (.loop test step .skip true :: ss) Q := by
  intro cur k vs f
  let tail := ss.map Instr.exec ++ k
  have go (r : Nat) (s : α) (cur : Memory) (rank : ann.rank s = r) (valid : ann.valid s)
      (frame : StateAt c cur (ann.slots s) (fill (ann.locals s) ρ)) :
      ∃ out ρ' t, Q ρ' t ∧ StateAt c out t ρ' ∧
        To p (.live (loopTest test step .skip ++ tail) vs cur) (.live k vs out) := by
    induction r using Nat.strongRecOn generalizing s cur with
    | ind r ih =>
      have check := guard s valid _ _ frame
      cases r with
      | zero =>
        obtain ⟨_,_,_,q,g,path⟩ := exit s valid rank cur k vs frame
        rw [rank] at check
        refine ⟨_,_,_,q,g,(check _ _).trans ?_⟩
        exact (To.choose (b := false) rfl).trans path
      | succ r =>
        obtain ⟨mid,_,_,⟨u,v,lt,rfl,rfl⟩,g,path⟩ :=
          body s valid (by omega) cur (.again test step .skip :: tail) vs frame
        obtain ⟨_,_,_,q,g',rest⟩ := ih _ (by omega : ann.rank u < r+1) u mid rfl v g
        rw [rank] at check
        refine ⟨_,_,_,q,g',(check _ _).trans ?_⟩
        refine (To.choose (b := true) rfl).trans (path.trans ?_)
        refine To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs mid)
          rfl rfl ?_
        exact (Exec.skip _ _).trans rest
  rw [locals,cost] at f
  obtain ⟨_,_,_,q,g,path⟩ := go _ start cur rfl initial f
  exact ⟨_,_,_,q,g,To.step rfl rfl path⟩

end Theseus.Framework.Buffer.Scalar
