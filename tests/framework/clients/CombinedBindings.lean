import CombinedClient
import Theseus.Framework.SelectionMode
import Theseus.Framework.Occurrence
import AB
import BA
import ClientAB
import ClientBA

/-! Link the identical open consumer to both native declaration orders.
    No realization of either provider is available to these proofs. -/
namespace Combined.Native
open Theseus Theseus.Framework Theseus.Logic

variable {p h : Program}

structure Source (p : Program) where
  entry : Definition p
  makeTotal : Definition p
  advance : Definition p
  observe : Definition p
  adopt : Definition p
  destroy : Definition p
  transfer : Definition p
  get : Definition p
  reset : Definition p

def query (labels : Declarations p) : Except (List String) (Source p) := do
  return ⟨← definition p "main",
    ← select labels (.constructor "Accumulator") (some "void (int) noexcept"),
    ← select labels (.method "Accumulator" "advance") (some "bool () noexcept"),
    ← select labels (.method "Accumulator" "get") (some "int () const noexcept"),
    ← select labels (.constructor "OwnerCell") (some "void (int *) noexcept"),
    ← select labels (.destructor "OwnerCell") (some "void () noexcept"),
    ← select labels (.method "OwnerCell" "transfer_to") (some "bool (OwnerCell &) noexcept"),
    ← select labels (.method "OwnerCell" "get") (some "int *() const noexcept"),
    ← select labels (.method "OwnerCell" "reset") (some "void (int *) noexcept")⟩

def Source.a (d : Source p) : Accumulator.Client.Names :=
  ⟨d.makeTotal.key,d.advance.key,d.observe.key⟩
def Source.b (d : Source p) : Owner.Names :=
  ⟨d.transfer.key,d.get.key,d.reset.key,d.destroy.key⟩
def Source.ctor (d : Source p) := d.adopt.key

structure Checked (h : Program) {p : Program} (d : Source p) (i j : Nat) : Prop where
  link : Header.Linked h p
  position : p.funcs[19]? = some d.entry.fn
  makeAt : p.funcs[i]? = some d.makeTotal.fn
  advanceAt : p.funcs[i+1]? = some d.advance.fn
  observeAt : p.funcs[i+2]? = some d.observe.fn
  adoptAt : p.funcs[j]? = some d.adopt.fn
  destroyAt : p.funcs[j+1]? = some d.destroy.fn
  transferAt : p.funcs[j+3]? = some d.transfer.fn
  key : d.entry.key = "main"
  entry : d.entry.signature = ⟨[],.int,false,false⟩
  makeTotal : d.makeTotal.signature =
    ⟨[(.ptr Accumulator.Client.ty,false),(.int,false)],.void,true,false⟩
  advance : d.advance.signature = ⟨[(.ptr Accumulator.Client.ty,false)],.bool,true,false⟩
  observe : d.observe.signature = ⟨[(.ptr Accumulator.Client.ty,false)],.int,true,false⟩
  adopt : d.adopt.signature =
    ⟨[(.ptr Owner.Client.ty,false),(.ptr .int,false)],.void,true,false⟩
  destroy : d.destroy.signature = ⟨[(.ptr Owner.Client.ty,false)],.void,true,false⟩
  transfer : d.transfer.signature =
    ⟨[(.ptr Owner.Client.ty,false),(Owner.Client.ty,true)],.bool,true,false⟩
  body : d.entry.fn.body = main d.a d.b d.ctor

def ab := cpp_select% (query Pair.clientAB_declarations)
def ba := cpp_select% (query Pair.clientBA_declarations)

theorem abChecked : Checked Pair.ab ab 0 14 := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl

theorem baChecked : Checked Pair.ba ba 5 0 := by
  constructor
  · constructor <;> first | rfl | decide
  all_goals rfl
