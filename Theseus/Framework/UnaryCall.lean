import Theseus.Framework.ScalarBind
import Theseus.Logic.ReturnRules

/-! Calls to ordinary functions or static methods with one int parameter.
The caller supplies the argument value. A private parameter slot and any
nested slots are retired before returning to every continuation. -/
namespace Theseus.Framework.Unary
open Logic Buffer

/-- The null block is reserved. All original blocks are unchanged, since
the store in this frame is the *initial* memory. -/
abbrev Preserves (m out : Memory) (slots : Nat) := Frame m m out .null slots []

def Contract (p : Program) (key : String) (domain : Int → Prop)
    (answer : Int → Value) (slots : Nat) : Prop :=
  ∀ x, Fits x → domain x → ∀ (m : Memory), m.constantFloor = none →
    0 < m.blocks.size → m.blocks.size + slots ≤ 2^31 →
    ∀ (i : Info) (k : Code) (vs : Stack), ∃ out, Preserves m out slots ∧
      To p (.live (.invoke i key [0] :: k) (.num x :: vs) m)
        (.live k (answer x :: vs) out)

variable {m cur out : Memory} {p : Program} {id key : String}
  {domain : Int → Prop} {answer : Int → Value} {n slots : Nat}
  {ret : Ty} {e : Expr} {nt : Bool}

theorem initial (runtime : m.constantFloor = none) (pos : 0 < m.blocks.size) :
    Preserves m m 0 :=
  ⟨⟨rfl,rfl,.nil,by simp,by intros; omega⟩,pos,runtime,runtime,rfl,
    fun _ _ => rfl,fun _ _ _ => rfl,fun b h => ⟨b.cells,h⟩⟩

private theorem resume {ρ : Env} (outer : Frame m m cur .null n ρ)
    (inner : Preserves cur out slots) : Frame m m out .null (n + slots) ρ := by
  have size := outer.size
  have same (j : Nat) (lt : j < m.blocks.size) : m.blocks[j]? = out.blocks[j]? :=
    (outer.same j lt).trans (inner.same j (by omega))
  refine ⟨⟨by rw [inner.size,size,Nat.add_assoc],inner.visible.scopes.trans outer.scopes,
    outer.apart,?_,?_⟩,outer.within,outer.runtime,outer.storeRuntime,rfl,same,
    fun j hj _ => (same j hj).symm,fun b hb => ⟨b.cells,(same _ outer.within).symm.trans hb⟩⟩
  · intro d mem
    have h := outer.live d mem
    exact (inner.same _ (Array.getElem?_eq_some_iff.mp h).choose).symm.trans h
  · intro j lo hi
    by_cases lt : j < cur.blocks.size
    · rw [← inner.same _ lt]
      exact outer.cover j lo lt
    · exact .inl (inner.visible.retired _ (Nat.le_of_not_gt lt) hi)

/-- Pin lookup, signature and the *entire* function body. Any change
to the return expression becomes an obligation of the author. -/
def Selected (p : Program) (key id : String) (ret : Ty) (e : Expr) (nt : Bool) : Prop :=
  p.funcs.find? (·.name == key) =
    some ⟨key,[⟨id,.int,false⟩],ret,.block [.ret (some e)],nt⟩

/-- Return expressions that make calls may use further private slots. -/
theorem implementWith (selected : Selected p key id ret e nt)
    (direct : isVirtual key = false) (plain : id ≠ "this")
    (body : ∀ x, Fits x → domain x → ∀ (cur : Memory) (a : Addr),
      cur.lookup id = .ok (.loc a) → cur.load (.loc a) = .ok (.num x) →
      cur.constantFloor = none → 0 < cur.blocks.size → cur.blocks.size + slots ≤ 2^31 →
      ∀ (k : Code) (vs : Stack), ∃ out, Preserves cur out slots ∧
        To p (.live (.eval e :: k) vs cur) (.live k (answer x :: vs) out)) :
    Contract p key domain answer (1 + slots) := by
  intro x fits valid m runtime pos room i k vs
  let arg := Scalar.Arg.int id x
  let d := arg.binding 0
  have start := initial runtime pos
  have bound := Scalar.bindOne arg start.enter (by omega)
  let cur := grow m m.enter [[d]] d
  have f : Frame m m cur .null 1 [[d]] := start.enter.allocate rfl
  let tail := Instr.endCall key ret :: barrier nt k
  have enter : To p (.live (.invoke i key [0] :: k) (.num x :: vs) m)
      (.live (.exec (.block [.ret (some e)]) :: tail) vs cur) := by
    apply Segment.one _ rfl
    unfold Selected at selected
    have free : isMethod p key = false := by simp [isMethod,direct,selected,plain]
    have rt : m.inConstant = false := by simp [Memory.inConstant,runtime]
    have args : gather [0] (.num x :: vs) = ([.num x],vs) := rfl
    change [(dispatch p (.invoke i key [0]) k (.num x :: vs) m).2] = _
    simp only [dispatch,direct,Bool.false_eq_true,ite_false,Theseus.invoke,args,free]
    change bindParam m.enter ⟨id,.int,false⟩ (.num x) = .ok cur at bound
    simp [enterFunction,selected,rt,plain,List.foldlM,bound,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  have hit : resolve [[],[d]] id = some d := by
    simp [resolve,d,arg,Scalar.Arg.binding,Scalar.Arg.param]
  have slot := f.enter.slot hit (v := .num x) rfl (by exact True.intro)
  have size := f.enter.size
  obtain ⟨out,kept,eval⟩ := body x fits valid _ _ (f.enter.lookup hit)
    (slot.load (by simp)) f.enter.runtimeNow (by omega) (by omega)
    (.jump .ret :: .leave :: tail) vs
  have g := resume f.enter kept
  refine ⟨_,g.leave.leave,enter.trans (Arguments.block.trans ?_)⟩
  refine To.step (u := .live (.eval e :: .jump .ret :: .leave :: tail) vs cur.enter)
    rfl rfl (eval.trans ?_)
  refine (Arguments.jumpScope g.noDtor).trans ?_
  refine To.step (u := .live (.leave :: barrier nt k) (answer x :: vs) out.leave) rfl rfl ?_
  refine (To.leave g.leave.noDtor).trans ?_
  cases nt
  · exact .refl
  · exact Segment.one rfl rfl

/-- A pure return expression needs just the parameter slot. -/
theorem implement (selected : Selected p key id ret e nt)
    (direct : isVirtual key = false) (plain : id ≠ "this")
    (body : ∀ x, Fits x → domain x → ∀ (cur : Memory) (a : Addr),
      cur.lookup id = .ok (.loc a) → cur.load (.loc a) = .ok (.num x) →
      Eval p e cur (answer x) cur) :
    Contract p key domain answer 1 := by
  refine implementWith (slots := 0) selected direct plain ?_
  intro x fits valid cur a param read rt pos _ k vs
  exact ⟨_,initial rt pos,body x fits valid cur a param read k vs⟩

/-- The independently proved call rule, including all argument orders. -/
theorem Contract.call (checked : Contract p key domain answer slots)
    {x : Int} {i : Info} (fits : Fits x) (valid : domain x)
    (arg : Eval p e m (.num x) m) (runtime : m.constantFloor = none)
    (pos : 0 < m.blocks.size) (room : m.blocks.size + slots ≤ 2^31)
    (k : Code) (vs : Stack) :
    ∃ out, Preserves m out slots ∧
      To p (.live (.eval (.call i key [e]) :: k) vs m) (.live k (answer x :: vs) out) := by
  obtain ⟨out,kept,run⟩ := checked x fits valid m runtime pos room i k vs
  exact ⟨out,kept,Arguments.call1.trans ((arg _ _).trans run)⟩

end Theseus.Framework.Unary
