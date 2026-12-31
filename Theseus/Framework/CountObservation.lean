import Theseus.Framework.CountContinuation
import Theseus.Framework.DiscoverConcrete

/-! One call followed by a count of a single value in the returned
    slice. The continuation reads every cell from the same store, even
    when the call admits more than one execution. -/
namespace Theseus.Framework.Buffer.Mutable.Concrete
open Logic Logic.Indexed Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

def countProbe (e : Expr) (m : Memory) (a : Addr) (n : Nat) (needle : Int) : State :=
  .live (.eval e :: countCode a n needle) [] m

def counts (p : Program) (e : Expr) (m : Memory) (a : Addr) (n : Nat) (needle z : Int) : Prop :=
  Reaches p .all (countProbe e m a n needle) (.final (.normal z))

variable {p : Program} {m : Memory} {z : Int}

theorem consequenceCount {fn : String} {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    {cost : Nat} {post : Mutable.Post} {a : Addr} {g : Nat} {xs : List Int}
    {k : Int} {i : Info} {actual : List Expr} {needle : Int}
    (h : Contract p fn layout domain cost post)
    (values : List.Forall₂ (fun expr v => Eval p expr m v m) actual
      ((layout a xs.length k).map Scalar.Arg.value))
    (valid : Range m a xs.length) (permit : domain xs k)
    (room : m.blocks.size + cost ≤ 2^31)
    (unique : ((grants a g xs).map Prod.fst).Nodup)
    (cells : (checkBatch m (grants a g xs)).isSome)
    (small : xs.length ≤ 2147483647)
    (path : counts p (.call i fn actual) m a xs.length needle z) :
    ∃ ys v, post xs k ys v ∧ ys.length = xs.length ∧ (ys.count needle : Int) = z := by
  apply followNormal (Q := fun r => ∃ ys v, post xs k ys v ∧
    ys.length = xs.length ∧ (ys.count needle : Int) = r) path
  intro γ
  have run := h γ m a g xs k i actual values valid permit room
    (countCode a xs.length needle) []
  refine of_scalar.trans ((issue_checked unique cells).trans ?_)
  rw [grants_slice]
  refine (bupd_mono ?_).trans wp_update
  apply run.use
  intro exit out ev
  iintro ⟨W,⟨%ys,%v,%facts,S⟩⟩
  obtain ⟨rfl,ok,_,len,_⟩ := facts
  ihave %found := sliceValues $$ [$W $S]
  have afterCall := count_steps (p := p) (ys := ys) (m := out) (a := a) (g := g)
    v needle (by rwa [len]) (fun j hj => found j _ (cell_eq hj))
  rw [len] at afterCall
  apply To.wp afterCall
  apply wp_end
  unfold normalPost
  iintro -
  ipureintro
  exact ⟨ys,v,ok,len,rfl⟩

/-- The final integer is the caller's count. A fault or an exhausted
    step budget provides no evidence. -/
def DisprovesCount (d : Definition p) (allowed : List Int → Int → Prop)
    (writes : List Int → Int → Nat → Prop) (result : Mutable.Post)
    (xs : List Int) (k needle z : Int) : Prop :=
  (∃ plan, Flow.discover d.fn = .ok plan ∧
    counts p (call d plan xs k) (caller xs) base xs.length needle z) ∧ allowed xs k ∧
    (Fits k ∧ Fits xs.length ∧ ∀ x ∈ xs, Fits x) ∧ needle ∈ xs ∧
    (∀ ys v, result xs k ys v → ys.length = xs.length → (ys.count needle : Int) = z → False) ∧
    ¬ specimen d allowed writes result

theorem checkedCount {d : Definition p} {allowed : List Int → Int → Prop}
    {writes : List Int → Int → Nat → Prop} {result : Mutable.Post}
    {xs : List Int} {k needle z : Int} (fuel : Nat)
    (plan : Flow.Plan)
    (found : Flow.discover d.fn = .ok plan)
    (values : List.Forall₂ (fun e v => Eval p e (caller xs) v (caller xs))
      (args d plan xs k) ((layout d plan base xs.length k).map Scalar.Arg.value))
    (fits : Fits k ∧ Fits xs.length ∧ ∀ x ∈ xs, Fits x)
    (permit : allowed xs k) (room : (caller xs).blocks.size + plan.slots ≤ 2^31)
    (unique : ((grants base 0 xs).map Prod.fst).Nodup)
    (cells : (checkBatch (caller xs) (grants base 0 xs)).isSome)
    (mem : needle ∈ xs)
    (obs : observedInt (run p fuel
      (countProbe (call d plan xs k) (caller xs) base xs.length needle)) = some z)
    (reject : ∀ ys v, result xs k ys v → ys.length = xs.length → (ys.count needle : Int) = z → False) :
    DisprovesCount d allowed writes result xs k needle z := by
  have normal : ∀ o, observedInt o = some z → o = some (.normal z) := by
    rintro (_ | (_ | _ | _)) <;> simp [observedInt]
  obtain ⟨_,path,done⟩ := run_sound (mode := .all) (normal _ obs)
  cases done
  refine ⟨⟨plan,found,path⟩, permit, fits, mem, reject, ?_⟩
  rintro ⟨other,h,spec⟩
  rw [found] at h
  cases h
  have valid : Range (caller xs) base xs.length :=
    ⟨by decide, ⟨data xs, rfl, rfl, rfl, by simp [base,data, Nat.le_max_right]⟩, rfl⟩
  have small : xs.length ≤ 2147483647 := by have := fits.2.1.2; omega
  obtain ⟨ys,v,ok,len,seen⟩ := consequenceCount spec values valid permit room unique cells small path
  exact reject ys v ok.2 len seen

end Theseus.Framework.Buffer.Mutable.Concrete
