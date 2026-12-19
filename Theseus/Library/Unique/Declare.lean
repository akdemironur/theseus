import Theseus.Library.Unique.Spec

/-! Public declaration rules. Evaluate the initializer after reserving
the local. The argument may allocate an integer or release a different
owner in the caller's scope. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {f : Fresh} {k : Code} {vs : Stack}
  {o i : Info} {x : Int} {e : Expr} {d : Site} {h : Holding}

theorem View.reserve (V : View) (valid : V.valid f.before d h) :
    V.valid f.destination d h :=
  ⟨V.frame valid.1 (fun _ own => f.prior (V.in_bounds valid.1 own)),
    valid.2.transport (fun _ _ lt => f.prior lt)⟩

theorem Empty.declare (call : Empty p V) (type : i.ty = ty) (nz : f.bs.size ≠ 0)
    (rt : f.before.constantFloor = none) (room : f.bs.size + 3 ≤ 2^31) :
    Rule γ p (.live (.exec (f.stmt i emptyName []) :: k) vs f.before) f.before
      iprop(emp) k vs (created V γ f f.destination 2 none) := by
  intro hist post frame next
  apply To.wp (Fresh.begin_empty (by omega))
  have rule := call γ f _ i k vs (f.pending nz rt) type
    (by simp only [Fresh.destination,Array.size_push]; omega)
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,-,F⟩
  imod f.issue nz rt $$ W with ⟨W,R⟩
  imodintro
  iapply rule hist post frame next $$ [$W $R $F]

def initialValue (f : Fresh) (x : Int) : Holding := some (f.destination.blocks.size,x)
def initialized (f : Fresh) (x : Int) :=
  Dynamic.install f.destination (Dynamic.scalar x)

theorem Adopt.fresh (call : Adopt p V) (type : i.ty = ty) (scalar : o.ty = .ptr .int)
    (arg : Eval p e f.destination (.num x) f.destination)
    (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (room : f.bs.size + 5 ≤ 2^31) :
    Rule γ p (.live (.exec (f.stmt i adoptName [.newObj o none (some e)]) :: k) vs f.before)
      f.before iprop(emp) k vs (created V γ f (initialized f x) 3 (initialValue f x)) := by
  intro hist post frame next
  have pending := f.pending nz rt
  have size : f.destination.blocks.size = f.bs.size + 1 := Array.size_push _
  have fresh := Dynamic.scalar_allocated x (m := f.destination) (by omega) pending.runtime
  have midway : Pending f (initialized f x) :=
    ⟨nz,rfl,(fresh.prior _ pending.bound).trans pending.root, fresh.runtime⟩
  have rule := call γ f _ i (initialValue f x) k vs midway type (Target.fresh fresh)
    (by unfold initialized; rw [fresh.size,size]; omega)
  apply To.wp (Fresh.begin_arg (by omega))
  apply To.wp (Dynamic.new_scalar scalar arg (by omega) _ _)
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,-,F⟩
  imod f.issue nz rt $$ W with ⟨W,R⟩
  imod asset.fresh fresh $$ W with ⟨W,A⟩
  imodintro
  have use := rule hist post frame next
  dsimp only [initialized,initialValue,targetOf,Option.map_some,ptr,Dynamic.addr] at use ⊢
  iapply use $$ [$W $R $A $F]

theorem Move.declare (call : Move p V) (type : i.ty = ty)
    (arg : Eval p e f.destination (.loc d.loc) f.destination)
    (valid : V.valid f.before d h) (rt : f.before.constantFloor = none)
    (ordinary : Object.Ordinary k) (room : f.bs.size + 5 ≤ 2^31) :
    Rule γ p (.live (.exec (f.stmt i moveName [e]) :: k) vs f.before)
      f.before (V.own γ d h) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [] ∧ Created f f.destination out 4 (· = d.member) ∧
        V.valid out (f.site f.destination) h ∧ V.valid out d none⌝ ∗
        V.own γ (f.site f.destination) h ∗ V.own γ d none)) := by
  intro hist post frame next
  have lt : d.member < f.bs.size := (V.bound valid.1).1
  have rule := call γ f _ d i h k vs (f.pending (by omega) rt) type (V.reserve valid) lt ordinary
    (by simp only [Fresh.destination,Array.size_push]; omega)
  apply To.wp (Fresh.begin_arg (by omega))
  apply To.wp (arg _ _)
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,H,F⟩
  imod f.issue (by omega) rt $$ W with ⟨W,R⟩
  imodintro
  iapply rule hist post frame next $$ [$W $R $H $F]

end Theseus.Library.Unique
