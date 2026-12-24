import tests.framework.lowering.EntryStart
import Theseus.Framework.LowerProof

namespace Theseus.Framework.Lower.Entry

variable {p : Program} {f : Fn} {site : String} {m : Memory} {a : Actual f}

def actual : Actual f → Value
  | .byValue _ n => .num n
  | .byRef _ addr => .loc addr

def call (site : String) (a : Actual f) (m : Memory) : State :=
  .live [.invoke (intR site) f.key [0]] [actual a] m

def image (site : String) (a : Actual f) (m : Memory) : Point → State
  | .pending => call site a m
  | .afterBind t => t.image

/-- Plain runtime function with one non-this parameter and no exception barrier. -/
structure Dispatch (p : Program) (f : Fn) : Prop where
  found : p.funcs.find? (·.name == f.key) = some f.emit
  ordinary : isVirtual f.key = false
  free : (f.param.id == "this") = false

theorem clean (site : String) (a : Actual f) (h : Flat m) : Clean (first site a m) := by
  cases a with
  | byValue kind n =>
    by_cases full : 2147483648 ≤ m.blocks.size
    · simp [first,prepare,full,fault,Clean]
    · simp [first,prepare,full,Fn.entry,Clean,fresh,Flat] at h ⊢ <;> exact h
  | byRef kind addr =>
    cases e : m.element addr with
    | error err => cases err <;> simp [first,prepare,e,fault,Clean]
    | ok b => simp [first,prepare,e,Fn.entry,Clean,aliasStore,Flat] at h ⊢ <;> exact h

/-- The two independently defined scope constructors agree with bindParam,
including allocation failure and invalid reference addresses. -/
theorem binding (m : Memory) (a : Actual f) :
    bindParam m.enter f.param (actual a) = prepare m a := by
  cases a with
  | byValue kind n =>
    rw [show f.param = ⟨f.arg.id,.int,false⟩ by simp [Fn.param,kind]]
    change m.enter.bind f.arg.id false (.num n) (some .int) = _
    by_cases full : 2147483648 ≤ m.blocks.size <;>
      simp [Memory.bind,Memory.reserve,Memory.enter,prepare,full,fresh] <;> rfl
  | byRef kind addr =>
    rw [show f.param = ⟨f.arg.id,.record "SearchKey",true⟩ by simp [Fn.param,kind]]
    have same : m.enter.element addr = m.element addr := rfl
    cases e : m.element addr <;>
      simp [bindParam,actual,Memory.bind,same,e,prepare,aliasStore] <;> rfl

private theorem enter (d : Dispatch p f) (runtime : m.inConstant = false) (v : Value) :
    enterFunction p f.key [v] [] [] m =
      (do let start ← bindParam m.enter f.param v
          return .live [.exec f.body,.endCall f.key .int] [] start) := by
  cases b : bindParam m.enter f.param v <;>
    simp [enterFunction,d.found,runtime,Fn.emit,d.free,List.foldlM,b] <;> rfl

theorem dispatch (d : Dispatch p f) (runtime : m.inConstant = false) (site : String)
    (a : Actual f) : Step p .all (call site a m) (first site a m).image := by
  have one : gather [0] [actual a] = ([actual a],[]) := rfl
  have plain : isMethod p f.key = false := by
    simp [isMethod,d.ordinary,d.found,Fn.emit,d.free]
  have eq : Theseus.invoke p (intR site) f.key [0] [] [actual a] m =
      (first site a m).image := by
    cases b : prepare m a with
    | ok start =>
      simp [Theseus.invoke,one,plain,d.found,enter d runtime,binding,b,first] <;> rfl
    | error e =>
      cases e <;> simp [Theseus.invoke,one,plain,d.found,enter d runtime,binding,b,first] <;> rfl
  rw [← eq]
  exact Step.invoke d.ordinary

theorem simulate (d : Dispatch p f) (runtime : m.inConstant = false) (h : Flat m)
    {n : Nat} {endpt : Point} (path : FromCall site a m n endpt) :
    Steps p .all n (call site a m) (image site a m endpt) ∧
    Ledger.Walk p .all (call site a m) [] (image site a m endpt) := by
  cases path with
  | zero => exact ⟨.refl,.refl⟩
  | bound body =>
    obtain ⟨steps,walk,_⟩ := body.simulate p (clean site a h)
    have atEntry := dispatch d runtime site a
    have w := Ledger.Walk.cons atEntry walk
    have silent : Ledger.observe (call site a m) (first site a m).image = [] := rfl
    rw [silent] at w
    exact ⟨.cons atEntry steps,w⟩

theorem safe (d : Dispatch p f) (runtime : m.inConstant = false) (h : Flat m)
    (noFault : ∀ e, ¬ Reaches p .all (call site a m) (.final (.fault e)))
    (e : Fault) (n : Nat) : ¬ FromCall site a m n (.afterBind (.final (.fault e))) :=
  fun path => noFault e (simulate d runtime h path).2.reaches

theorem partialPost (d : Dispatch p f) (runtime : m.inConstant = false) (h : Flat m)
    {Q : Int → Prop}
    (post : ∀ z, Reaches p .all (call site a m) (.final (.normal z)) → Q z)
    {z : Int} {n : Nat} (path : FromCall site a m n (.afterBind (.final (.normal z)))) : Q z :=
  post z (simulate d runtime h path).2.reaches

#print axioms binding
#print axioms dispatch
#print axioms simulate
#print axioms safe
#print axioms partialPost

end Theseus.Framework.Lower.Entry
