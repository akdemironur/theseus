import Theseus.Framework.RangeRules
import Theseus.Framework.Select

/-! Free functions taking a mutable pointer and a length. The caller
    receives the transformed range, all unrelated resources and exact
    stack cost. The invocation checks both argument orders. -/
noncomputable section
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Contract (p : Program) (fn : String) (domain : List Int → Prop)
    (cost : Nat → Nat) (update : List Int → List Int) : Prop :=
  ∀ (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (i : Info) (arg len : Expr),
    Eval p arg m (.ptr a) m → Eval p len m (.num xs.length) m →
    Range m a xs.length → domain xs → m.blocks.size + cost xs.length ≤ 2^31 →
    Expression γ p (.call i fn [arg,len]) m (slice γ a g xs)
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Footprint m out a (cost xs.length)⌝ ∗
        slice γ a g (update xs)))

def argData (id : String) (a : Addr) : Binding := ⟨id,0,.ptr .int,some (.ptr a),true⟩
def argSize (id : String) (n : Nat) : Binding := ⟨id,1,.int,some (.num n),true⟩
def args (data len : String) (a : Addr) (n : Nat) : Env :=
  [[argSize len n,argData data a]]

def withData (m : Memory) (data : String) (a : Addr) :=
  grow m m.enter [[argData data a]] (argData data a)

def withArgs (m : Memory) (data len : String) (a : Addr) (n : Nat) :=
  grow m (withData m data a) (args data len a n) (argSize len n)

def barrier (nonThrowing : Bool) (k : Code) := if nonThrowing then Instr.barrier :: k else k

variable {p : Program} {m store cur : Memory} {a : Addr} {data len : String}
  {n : Nat} {k : Code} {vs : Stack} {γ : GName}

theorem invoke (d : Definition p) (ps : d.fn.params = [⟨data,.ptr .int,false⟩,⟨len,.int,false⟩])
    (result : d.fn.result = .void) (direct : isVirtual d.key = false) (plain : data ≠ "this")
    (room : m.blocks.size + 2 ≤ 2^31) (r : Range m a n)
    {info : Info} {order : List Nat} {stack : Stack}
    (gathered : gather order stack = ([.ptr a,.num n],vs)) :
    To p (.live (.invoke info d.key order :: k) stack m)
      (.live (.exec d.fn.body :: .endCall d.key .void :: barrier d.fn.nonThrowing k)
        vs (withArgs m data len a n)) := by
  have free : isMethod p d.key = false := by
    simp only [isMethod,direct,d.found]
    cases hd : d.fn
    rw [hd] at ps
    simp only at ps
    subst_vars
    simp [plain]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,r.runtime]
  have ptr : bindParam m.enter ⟨data,.ptr .int,false⟩ (.ptr a) = .ok (withData m data a) := by
    have space : ¬ m.blocks.size ≥ 2^31 := by omega
    simp [bindParam, Memory.bind, Memory.enter, Memory.reserve,space,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  have count : bindParam (withData m data a) ⟨len,.int,false⟩ (.num n) =
      .ok (withArgs m data len a n) := by
    have first : (withData m data a).blocks.size = m.blocks.size+1 :=
      Array.size_push ..
    have space : ¬ (withData m data a).blocks.size ≥ 2^31 := by omega
    simp [bindParam, Memory.bind,Memory.reserve,space,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [first]
    rfl
  refine Segment.one ?_ rfl
  change [(dispatch p (.invoke info d.key order) k stack m).2] = _
  simp only [dispatch,direct,Bool.false_eq_true,ite_false,Theseus.invoke,gathered,free]
  simp [enterFunction,d.found,runtime,ps,result,plain,List.foldlM,ptr,count,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem leave {ds : List Binding} (f : Frame m store cur a n [ds])
    {name : String} (notMain : name ≠ "main") (noThrow : Bool) :
    To p (.live (.endCall name .void :: barrier noThrow k) vs cur)
      (.live k (.unit :: vs) cur.leave) := by
  refine To.step (u := .live (.leave :: barrier noThrow k) (.unit :: vs) cur) ?_ rfl ?_
  · change [fallthrough name .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  apply Segment.trans (To.leave f.noDtor) (w := [])
  cases noThrow
  · exact .refl
  · exact Segment.one rfl rfl

theorem Frame.restore (f : Frame m store cur a n []) : heap γ store ⊢ heap γ cur := by
  apply heap.transport _ f.runtimeNow
  intro j b hx
  have lt := (Array.getElem?_eq_some_iff.mp hx).choose
  rw [f.limit] at lt
  exact (f.same j lt).symm.trans hx

/-- The user's body obligation starts in the lexical parameter environment
    and must account for all locals before the function falls through. -/
def Body (d : Definition p) (data len : String) (domain : List Int → Prop)
    (cost : Nat → Nat) (update : List Int → List Int) : Prop :=
  ∀ (c : Input) (xs : List Int), c.length = xs.length → domain xs →
    c.caller.blocks.size + cost xs.length ≤ 2^31 →
    Runs p c (args data len c.base xs.length) 2 xs [d.fn.body]
      (fun ρ used ys => (∃ ds, ρ = [ds]) ∧ used = cost xs.length ∧ ys = update xs)

theorem implement (d : Definition p) (ps : d.fn.params = [⟨data,.ptr .int,false⟩,⟨len,.int,false⟩])
    (result : d.fn.result = .void) (direct : isVirtual d.key = false)
    (plain : data ≠ "this") (notMain : d.key ≠ "main")
    {domain : List Int → Prop} {cost : Nat → Nat} {update : List Int → List Int}
    (base : ∀ xs, domain xs → 2 ≤ cost xs.length)
    (body : Body d data len domain cost update) :
    Contract p d.key domain cost update := by
  intro γ m a g xs i arg length ptr sz r valid room k vs hist Φ R next
  have entry : Frame m m (withArgs m data len a xs.length) a 2 (args data len a xs.length) := by
    have first : Frame m m (withData m data a) a 1 [[argData data a]] :=
      (Frame.start r).enter.allocate rfl
    exact first.allocate rfl
  apply wp_call2 ptr sz
  intro order stack gathered
  have min := base xs valid
  apply To.wp (invoke d ps result direct plain (by omega) r gathered)
  let c : Input := ⟨γ,m,a,g,xs.length,r⟩
  refine BIBase.Entails.trans sep_assoc.mpr ?_
  apply body c xs rfl valid room _ _ R (.endCall d.key .void :: barrier d.fn.nonThrowing k)
    vs hist Φ entry
  rintro ρ used ys store cur ⟨⟨ds,rfl⟩,rfl,rfl⟩ f
  apply To.wp (leave f notMain _)
  have auth : heap γ store ⊢ heap γ cur.leave := f.leave.restore
  have resume := next (.value .unit) cur.leave []
  simp only [Logic.resume,List.append_nil] at resume
  change (heap γ store ∗ slice γ a g (update xs)) ∗ R ⊢ _
  iintro ⟨⟨W,X⟩,F⟩
  ihave W := auth $$ W
  iapply resume
  iframe
  ipureintro
  exact ⟨trivial,trivial,f.leave.visible⟩

end Theseus.Framework.Buffer
