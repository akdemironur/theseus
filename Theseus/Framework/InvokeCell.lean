import Theseus.Framework.FieldEffect

/-! One mutable field, with a separately framed resource. The supplied
view laws describe memory and ownership only. No call, method name,
program, selected effect, arithmetic proof or return value occurs in
those laws. The field effect is proved against the imported body. -/
noncomputable section
namespace Theseus.Framework.Invoke
open Logic Logic.Indexed Library.Method Iris Iris.BI
local bi (IProp CppGF)

structure Cell (S T : Type) where
  loc : S → Addr
  field : S → Addr
  cls : String
  key : String
  header : S → Block
  contents : S → T → Block
  gen : Nat
  ty : Ty
  value : T → Value
  addr : T → Addr
  pointer : ∀ q, value q = .ptr (addr q)
  live : Memory → S → Prop
  valid : Memory → T → Prop
  ready : Memory → S → T → Prop
  hold : GName → S → T → Assertion
  report : Memory → Memory → Nat → S → Prop
  recover : ∀ {γ m s q}, live m s → valid m q →
    iprop(heap γ m ∗ hold γ s q ⊢ ⌜ready m s q⌝)
  slot : ∀ {m s q}, ready m s q →
    MemberSlot m (loc s) (field s) cls key (header s) (contents s q) gen ty (.ptr (addr q))
  store : ∀ {m s q r} (n : Nat), ready m s q → valid m r →
    let out := padded (put m (field s) (contents s q) (value r)) n
    live out s ∧ valid out q ∧ report m out n s ∧
      ∀ γ, iprop(heap γ m ∗ hold γ s q ⊢ |==> (heap γ out ∗ hold γ s r))

variable {S T : Type} {p : Program} {m : Memory} {s : S} {q r : T} {name : String}
  {vs args : Stack} {γ : GName} {k : Code} {F E : Assertion} {n : Nat}

theorem Cell.commit (C : Cell S T)
    (ordinary : Object.Ordinary k) (before : C.live m s ∧ C.valid m q)
    (room : m.blocks.size + n ≤ 2^31)
    (target : C.valid m r)
    (unit : E = iprop(emp))
    (run : C.ready m s q → FieldEffect p name (C.loc s) args m
      (put m (C.field s) (C.contents s q) (C.value r)) (.ptr (C.addr q)) n) :
    Invocation γ p name (.ptr (C.loc s) :: args) m iprop(C.hold γ s q ∗ F) k vs
      (fun e out word => iprop(⌜e = .value (C.value q) ∧ word = [] ∧ C.live out s ∧ C.valid out q ∧
        C.report m out n s⌝ ∗ (C.hold γ s r ∗ E) ∗ F)) := by
  subst E
  apply OrdinaryEffect.inspect (φ := C.ready m s q)
  · iintro ⟨W,H,-⟩
    iapply C.recover before.1 before.2 $$ [$W $H]
  intro ready
  obtain ⟨after,kept,report,update⟩ := C.store n ready target
  apply OrdinaryEffect.changed (FieldEffect.ordinary (run ready)) ordinary room (update γ)
  · cpp_spatial
  · cpp_gather
    exact ⟨congrArg _ (C.pointer q).symm,rfl,after,kept,report⟩

macro "cpp_field_change " laws:term:arg " using " link:term:arg : tactic =>
  `(tactic| (
    apply Cell.commit $laws
    case ordinary => assumption
    case before => assumption
    case room => assumption
    case target => first | assumption | trivial
    case unit => rfl
    case run =>
      intro access
      cpp_fields $link [Cell.slot $laws access]))

end Theseus.Framework.Invoke
