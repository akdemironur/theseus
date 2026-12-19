import Theseus.Library.Ring.IteratorLifetime
import Theseus.Library.Ring.ClientRules

/-! Calls returning iterators expose their declaration and cleanup sites.
In the condition of the weighted loop the end temporary binds to a
const reference after a qualification conversion. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace IteratorResult

def prvalue (loc : String) : Info := ⟨.record iteratorName,.prvalue,loc⟩
def materialized (loc : String) : Info := ⟨.record iteratorName,.lvalue,loc⟩

def temporary (d : Destination) (loc : String) (receiver : Expr) :=
  let call := Expr.call (prvalue loc) d.name [receiver]
  Expr.cast (materialized loc) "MaterializeTemporaryExpr"
    (match d with | .past true => .cast (prvalue loc) "NoOp" call | _ => call)

def declaration (id loc obj : String) : Stmt :=
  let i := prvalue loc
  .seq [.decl (Destination.binding id) (.cleanup i (.call i beginName [Client.self loc obj false]))]

def named (bs : Object.StorageMap) (sc : Scope) (rest : List Scope) (id : String) : IteratorResult :=
  ⟨bs,sc :: rest,.named id⟩

def binding (f : IteratorResult) (sc : Scope) (id : String) : Scope :=
  {sc with
    names := (id,f.site.loc) :: sc.names, owned := f.root :: sc.owned,
    exits := ("",.loc f.site.loc) :: sc.exits}

def Installed (f : IteratorResult) (sc : Scope) (id : String) (rest : List Scope) (out : Memory) :=
  out.scopes = f.binding sc id :: rest ∧ out.blocks.size = f.bs.size + 7 ∧
    (∀ j, j < f.bs.size → out.blocks[j]? = f.bs[j]?) ∧
    (∀ j, f.bs.size ≤ j → j < out.blocks.size → ¬ f.owns j → out.blocks[j]? = some none)

def acquired (f : IteratorResult) (I : IteratorView) (A : IteratorLifetime I) (V : View)
    (s : Site) (n : Nat) (γ : GName) (xs : List Int) (result : Exit)
    (shape : Memory → Prop) : Ensures :=
  fun e out ev => iprop(⌜e = result ∧ ev = [] ∧ shape out ∧ V.live s n out ∧ A.held f out ∧
      I.live f.site out⌝ ∗ V.own s n γ xs ∗ I.own f.site γ s.loc (f.dest.index xs.length) ∗
      f.storage γ)

end IteratorResult

def MakeTemporary (p : Program) (V : View) (I : IteratorView) (A : IteratorLifetime I) : Prop :=
  ∀ (f : IteratorResult) s n xs γ mReceiver loc k vs, V.live s n f.before →
    (∀ id, f.dest ≠ .named id) → Eval p mReceiver f.before.enter (.ptr s.loc) f.before.enter →
    Object.Ordinary k → f.bs.size + f.dest.cost ≤ 2^31 →
    Rule γ p (.live (.eval (IteratorResult.temporary f.dest loc mReceiver) :: k) vs f.before.enter)
      f.before (V.own s n γ xs) k vs (f.acquired I A V s n γ xs (.value (.loc f.site.loc))
        f.Constructed)

def MakeNamed (p : Program) (V : View) (I : IteratorView) (A : IteratorLifetime I) : Prop :=
  ∀ bs sc rest id s n xs γ obj loc k vs,
    let f := IteratorResult.named bs sc rest id
    V.live s n f.before → f.before.lookup obj = .ok (.loc s.loc) → obj ≠ id →
    Object.Ordinary k → f.bs.size + 7 ≤ 2^31 →
    Rule γ p (.live (.exec (IteratorResult.declaration id loc obj) :: k) vs f.before)
      f.before (V.own s n γ xs) k vs
        (f.acquired I A V s n γ xs .fall (f.Installed sc id rest))

structure Iterators (p : Program) (V : View) (I : IteratorView) (A : IteratorLifetime I) : Prop
    extends IteratorOps p V I where
  temporary : MakeTemporary p V I A
  named : MakeNamed p V I A
  retire : RetireIterator p I A

end Theseus.Library.Ring
