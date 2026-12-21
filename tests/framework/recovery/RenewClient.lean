import Theseus.Framework.Renewal
import Theseus.Logic.IntClients
import Theseus.Logic.CheckedBatch
import Theseus.Logic.Transfer

/-! Public client of scalar placement through an alias. The value of the
    replacement equals the old value. Its cell ticket must still change. -/
noncomputable section
namespace Theseus.Tests.Renew
open Logic Logic.Indexed Framework Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 4096

def x : Addr := ⟨1,0⟩
def y : Addr := ⟨2,0⟩
def value := IntClients.integer "d0" 41
def kept := IntClients.integer "d1" 7
def localScope : Scope :=
  {names := [("d2",x),("d1",y),("d0",x)],owned := [2,1]}
def atCall : Memory := ⟨#[none,some value,some kept],[localScope,{}]⟩
def reserved := {value with phase := Phase.reserved, generation := 1, cells := ∅}
def gap : Memory := {atCall with blocks := #[none,some reserved,some kept]}
def successor := {value with generation := 1}
def after : Memory := {atCall with blocks := #[none,some successor,some kept]}
def reclaimed : Memory := ⟨#[none,none,none],[{}]⟩

def get (col id : String) : Expr :=
  let i : Info := ⟨.int,.prvalue,"tests/framework/renew.cpp:8:" ++ col⟩
  .cast i "LValueToRValue" (.var {i with cat := .lvalue} id)
def answer : Expr := .binary ⟨.int,.prvalue,"tests/framework/renew.cpp:8:10"⟩ "+"
  (get "10" "d2") (get "18" "d1")
def tail : Code := [.exec (.ret (some answer)),.leave,.endCall "main" .int]
def returning : Code := [.jump .ret,.endCall "main" .int]

variable {p : Program} {d : Definition p} {s : PlacementSite d} {γ : GName} {m : Memory}

def Begin (s : PlacementSite d) :=
  To p (initial p) (.live (.eval s.expression :: .drop :: tail) [] atCall)

/-- The owner permissions and the distinct kept cell stay with the caller. -/
def Contract (s : PlacementSite d) :=
  ∀ γ, Renewal.Proves s γ atCall "d0" x 0 (.num 41) (integer γ x 0 41) (integer γ x 1 41)

def spare : Batch :=
  [(ownerKey 1,.owner .auto .int 1),(ownerKey 2,.owner .auto .int 1),
   (cellKey y,.cell 0 .int .live (.num 7))]
def localKeys (g : Nat) : Batch := (cellKey x,.cell g .int .live (.num 41)) :: spare

theorem issue :
    heap γ {} ⊢ |==> (heap γ atCall ∗ integer γ x 0 41 ∗ tickets γ spare) :=
  issue_checked (xs := localKeys 0) (by decide) rfl

theorem retire :
    heap γ after ∗ integer γ x 1 41 ∗ tickets γ spare ⊢ |==> heap γ reclaimed := by
  apply Batch.retire (xs := localKeys 1) (P := Valid after) (Q := Valid reclaimed)
  intro k e h outside
  obtain ⟨b,hb⟩ := h.present
  have lt : k.1 < 3 := (Array.getElem?_eq_some_iff.mp hb).choose
  exfalso
  apply outside
  rcases (show k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 by omega) with zero|one|two
  · rw [zero] at hb
    cases hb
  · rcases h.single (b := successor) one rfl rfl with rfl|rfl <;> decide
  · rcases h.single (b := kept) two rfl rfl with rfl|rfl <;> decide

theorem endpoint (pub : Renewal.Published atCall m "d0" x 0 (.num 41)) : m = after := by
  obtain ⟨intermediate,reserve,_,init⟩ := pub.reserved
  have start : atCall.changeScalar "d0" .reuse = .ok (gap,x) := rfl
  rw [start] at reserve
  cases reserve
  have stop : gap.initScalar x (.num 41) = .ok after := rfl
  rw [stop] at init
  cases init
  rfl

theorem bothOrders (pub : Renewal.Published atCall after "d0" x 0 (.num 41))
    (fresh : Slot after x successor 1 .int .live (.num 41))
    (other : Slot after y kept 0 .int .live (.num 7)) : Eval p answer after (.num 48) after := by
  have bound : after.lookup "d2" = .ok (.loc x) := (pub.frame.lookup "d2").trans rfl
  have saved : after.lookup "d1" = .ok (.loc y) := (pub.frame.lookup "d1").trans rfl
  exact Eval.add (n := 41) (y := 7) rfl (fun _ _ => rfl)
    (eval_read (Eval.var bound) fresh (by intro h; cases h))
    (eval_read (Eval.var saved) other (by intro h; cases h)) (by unfold Fits; decide)

/-- An arbitrary postcondition receives both observations and the
    reclaimed heap before main leaves the outer scope. -/
def Result (p : Program) :=
  ∀ γ Q, (Renewal.Published atCall after "d0" x 0 (.num 41) →
    iprop(heap γ reclaimed ⊢ wp p (.live returning [.num 48] reclaimed) [] Q)) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

theorem client (entry : Begin s) (api : Contract s)
    (origin : ∀ γ, initialWorld γ (initial p) = world γ {}) : Result p := by
  intro γ Q finish
  rw [origin]
  apply To.wp entry
  refine of_scalar.trans (BIBase.Entails.trans ?_ wp_update)
  iintro W
  imod issue $$ W with ⟨W,X,F⟩
  imodintro
  iapply ((api γ _ []).frame (tickets γ spare)).use (fun e out w => by
    iintro ⟨W,⟨⟨%facts,X⟩,F⟩⟩
    obtain ⟨rfl,rfl,pub⟩ := facts
    obtain rfl := endpoint pub
    have read : heap γ after ∗ tickets γ spare ⊢ ⌜∃ b, Slot after y b 0 .int .live (.num 7)⌝ := by
      simp only [spare,tickets]
      iintro ⟨W,-,-,Y,-⟩
      have use : heap γ after ∗ ticket γ (cellKey y) (.cell 0 .int .live (.num 7)) ⊢
          ⌜∃ b, Slot after y b 0 .int .live (.num 7)⌝ := Indexed.agreement
      iapply use $$ [$W $Y]
    ihave %one := Indexed.agreement $$ [$W $X]
    ihave %two := read $$ [$W $F]
    obtain ⟨b,h⟩ := one
    obtain ⟨c,g⟩ := two
    have hb : b = successor := Option.some.inj (Option.some.inj h.present.symm)
    have hc : c = kept := Option.some.inj (Option.some.inj g.present.symm)
    subst b c
    have go : To p (.live (.drop :: tail) [.ptr x] after)
        (.live returning [.num 48] reclaimed) :=
      To.step rfl rfl ((Arguments.ret (bothOrders pub h g)).trans (Arguments.jumpScope rfl))
    simp only [resume,List.nil_append]
    have final : heap γ after ∗ integer γ x 1 41 ∗ tickets γ spare ⊢
        wp p (.live returning [.num 48] reclaimed) [] Q := by
      refine BIBase.Entails.trans ?_ wp_update
      iintro A
      imod retire $$ A with W
      imodintro
      iapply finish pub $$ W
    iapply go.wp final $$ [$W $X $F]) $$ [$W $X $F]

theorem Result.verified (run : Result p) : VerifiedMain p (· = 48) (fun _ => False) := by
  intro γ
  apply run
  intro _
  apply (Arguments.mainReturn rfl).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

theorem Result.walk {w : Word} {o : Outcome} (run : Result p)
    (path : RollbackTrace.Walk p .all (initial p) w (.final o)) :
    o = .normal 48 ∧ w = [] ∧ Renewal.Published atCall after "d0" x 0 (.num 41) := by
  refine closed_post (Φ := fun v out => iprop(⌜out = .normal 48 ∧ v = [] ∧
    Renewal.Published atCall after "d0" x 0 (.num 41)⌝)) ?_ path BIBase.Entails.rfl
  intro γ
  apply run
  intro pub
  apply (Arguments.mainReturn rfl).wp
  apply wp_end
  iintro _
  ipureintro
  exact ⟨rfl,rfl,pub⟩

#print axioms issue
#print axioms retire
#print axioms endpoint
#print axioms bothOrders
#print axioms client
#print axioms Result.verified
#print axioms Result.walk
end Theseus.Tests.Renew
