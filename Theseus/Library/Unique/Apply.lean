import Theseus.Library.Unique.Contract

/-! Use the public methods in expressions. In particular, the receiver
is stable under the allocation in reset(new int(x)), for both argument
orders. The original asset must remain valid up to the invocation. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m out : Memory} {γ : GName} {s : Site} {h : Holding}
  {x : Int} {k : Code} {vs : Stack} {i o u : Info} {e : Expr} {pos : String}

theorem View.in_bounds (V : View) (l : V.live m s) {j} (owns : s.ownsBlock j) :
    j < m.blocks.size := by
  have facts := V.bound l
  rcases owns with rfl|rfl <;> omega

theorem View.after_new (V : View) (ok : V.valid m s h)
    (a : Dynamic.Allocated m out false 1 (some [x])) : V.valid out s h :=
  ⟨V.frame ok.1 (fun j own => a.prior j (V.in_bounds ok.1 own)),
    ok.2.transport (fun j _ lt => a.prior j lt)⟩

def receiver (pos : String) (v : Info) (id : String) :=
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (.var v id)

theorem View.receiver (V : View) (ok : V.live m s)
    (bound : m.lookup s.id = .ok (.loc s.loc)) :
    Eval p (Unique.receiver pos u s.id) m (.ptr s.loc) m :=
  Object.addressOf (.var bound) (V.address ok)

theorem Reset.fresh (call : Reset p V) (ordinary : Object.Ordinary k) (valid : V.valid m s h)
    (bound : m.lookup s.id = .ok (.loc s.loc)) (runtime : m.constantFloor = none)
    (type : o.ty = .ptr .int) (arg : Eval p e m (.num x) m)
    (room : m.blocks.size + 3 ≤ 2^31) :
    Rule γ p (.live (.eval (.call i resetName
      [receiver pos u s.id,.newObj o none (some e)]) :: k) vs m) m (V.own γ s h) k vs
      (replaced V γ (Dynamic.install m (Dynamic.scalar x)) s h (some (m.blocks.size,x))) := by
  have lt := (V.bound valid.1).1
  have a := Dynamic.scalar_allocated x (m := m) (by omega) runtime
  have after := V.after_new valid a
  have invoke := call γ _ s h (some (m.blocks.size,x)) k vs ordinary after
    (Target.fresh a) (by rw [a.size]; omega)
  refine invoke.unary_change (V.receiver valid.1 bound) (V.receiver after.1 ?_)
    (Dynamic.new_scalar type arg (by omega)) ?_
  · exact bound
  iintro ⟨W,H⟩
  imod asset.fresh a $$ W with ⟨W,A⟩
  imodintro
  iframe

theorem Reset.clear (call : Reset p V) (ordinary : Object.Ordinary k) (valid : V.valid m s h)
    (bound : m.lookup s.id = .ok (.loc s.loc)) (null : Eval p e m (.ptr .null) m)
    (room : m.blocks.size + 2 ≤ 2^31) :
    Rule γ p (.live (.eval (.call i resetName [receiver pos u s.id,e]) :: k) vs m)
      m (V.own γ s h) k vs (replaced V γ m s h none) := by
  have invoke := call γ _ s h none k vs ordinary valid trivial room
  refine Rule.consequence (invoke.unary (i := i) (V.receiver valid.1 bound) null) ?_ ?_
  · dsimp only [asset]
    iintro H
    iframe
  · intro _ _ _
    iintro H
    iexact H

end Theseus.Library.Unique
