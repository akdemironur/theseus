import Theseus.Logic.GuardModel
import Theseus.Logic.Start
import Theseus.Logic.Scalar

namespace Theseus.Logic
open Arguments Guard

namespace RestoreClient

/-! Source-level subexpressions with the positions and conversions in
the imported program. The entry equality checks all the definitions. -/

def pos (atLoc : String) (cat : Cat := .prvalue) : Info :=
  ⟨.int,cat,"tests/fixtures/logic/restore.cpp:" ++ atLoc⟩

def get (id atLoc : String) : Expr :=
  .cast (pos atLoc) "LValueToRValue" (.var (pos atLoc .lvalue) id)

def answer (op id here there last : String) : Expr :=
  .binary (pos here) op
    (.binary (pos here) "+" (get "d9" here) (get id there)) (get "d10" last)

def ordinary := answer "+" "d11" "23:16" "23:20" "23:24"
def handler := answer "-" "d12" "25:16" "25:20" "25:24"
def handlers : Handlers := [(some ⟨"d12",.int,false⟩,.block [.ret (some handler)])]
def referenceArg := Expr.var (pos "22:25" .lvalue) "d9"
def inc (here : String) := Expr.unary (pos here) "++" true (.var (pos here .lvalue) "d10")
def callInfo := pos "22:17"
def call := Expr.call callInfo fn [referenceArg, inc "22:28", inc "22:33"]
def entry := Stmt.block [
  .seq [.decl ⟨"d9",.int,false⟩ (.lit (pos "19:13") 40)],
  .seq [.decl ⟨"d10",.int,false⟩ (.lit (pos "20:13") 0)],
  .attempt (.block [.seq [.decl ⟨"d11",.int,false⟩ call], .ret (some ordinary)]) handlers]

set_option maxRecDepth 8192 in
theorem entry_eq : initial restore = .live [.exec entry, .endCall "main" .int] [] {} := rfl

def outer : Scope := { names := [("d10",addr 2), ("d9",x)], owned := [2,1] }
def counterBlock (n : Int) := integer n "d10"
def caller (n : Int) : Caller :=
  { id := "d9", generation := 0, left := some (counterBlock n),
    right := some { reserved with localDecl := "d11" },
    inner := { names := [("d11",addr 3)], owned := [3] }, outer, root := {} }
def continuation : Code :=
  [.initLocal callInfo ⟨"d11",.int,false⟩ (addr 3),.exec (.ret (some ordinary)),
    .leave,.handler handlers [],.leave,.endCall "main" .int]

def afterX : Memory :=
  ⟨#[none,some (integer 40 "d9")],[{ names := [("d9",x)], owned := [1] },{}]⟩
def afterI : Memory :=
  ⟨#[none,some (integer 40 "d9"),some (integer 0 "d10")],[outer,{}]⟩

private theorem chain {s t u : State} (h : To restore s t) (g : To restore t u) :
    To restore s u := h.trans g

/-- The two integer declarations enter the outer lexical scope. The
third declaration reserves storage before evaluating its initializer. -/
theorem setup : To restore (initial restore)
    (.live (.eval call :: continuation) [] ((caller 0).mem 40)) := by
  rw [entry_eq]
  refine chain Arguments.block (chain Arguments.seq ?_)
  refine chain (declLit (out := afterX) rfl rfl) (chain Arguments.seq ?_)
  refine chain (declLit (out := afterI) rfl rfl) (chain Arguments.attempt ?_)
  exact chain Arguments.block (chain Arguments.seq (declCall rfl))

theorem reference_eval (n : Int) :
    Eval restore referenceArg ((caller n).mem 40) (.loc x) ((caller n).mem 40) :=
  Eval.var rfl

theorem increment_eval (n : Int) (bound : Fits (n+1)) (here : String) :
    Eval restore (inc here) ((caller n).mem 40) (.num n) ((caller (n+1)).mem 40) :=
  Eval.postinc (a := addr 2) (Eval.var rfl) rfl rfl rfl bound rfl

def counter := addr 2

theorem x_during (n : Int) : HasInt ((caller n).mem 40) x ((caller n).cell 40) 40 :=
  ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem counter_during (n : Int) :
    HasInt ((caller n).mem 40) counter (counterBlock n) n :=
  ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem x_at_call : HasInt ((caller 2).mem 40) x ((caller 2).cell 40) 40 :=
  x_during 2

theorem counter_at_call : HasInt ((caller 2).mem 40) counter (integer 2 "d10") 2 :=
  counter_during 2

theorem separate : x.block ≠ counter.block := by decide

theorem count_after : ((caller 2).mem 40).load (.loc counter) = .ok (.num 2) :=
  counter_at_call.load
theorem handler_available : escapesCleanup ex continuation = false := rfl

end RestoreClient

open RestoreClient

/-- All parameter orders, including each position of x. Only the two
declaration-order tuples in the continuation premise can reach dispatch. -/
theorem restore_via (C : State → Prop)
    (compose : ∀ s t, To restore s t → C t → C s)
    (split : ∀ i f args k vs m,
      (∀ u, Step restore .all (.live (.eval (.call i f args) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f args) :: k) vs m))
    (post : ∀ order args,
      gather order args = ([.loc x,.num 0,.num 1], []) ∨
      gather order args = ([.loc x,.num 1,.num 0], []) →
      C (.live (.invoke callInfo fn order :: continuation) args ((caller 2).mem 40))) :
    C (initial restore) :=
  compose _ _ setup (call3 compose (split _ _ _ _ _ _)
    (reference_eval 0) (reference_eval 1) (reference_eval 2)
    (increment_eval 0 (by unfold Fits; decide) _) (increment_eval 0 (by unfold Fits; decide) _)
    (increment_eval 1 (by unfold Fits; decide) _) (increment_eval 1 (by unfold Fits; decide) _) post)


namespace RestoreClient

/-- The same read-only expression proof is used in both continuations.
The second addend is the local initialized by the call or the catch parameter. -/
theorem calculate {m : Memory} {id here there last : String} {y : Addr} {n z i : Int}
    (hx : m.lookup "d9" = .ok (.loc x)) (lx : m.load (.loc x) = .ok (.num n))
    (hy : m.lookup id = .ok (.loc y)) (ly : m.load (.loc y) = .ok (.num z))
    (hi : m.lookup "d10" = .ok (.loc counter)) (li : m.load (.loc counter) = .ok (.num i))
    (sumOK : Fits (n+z)) (addOK : Fits (n+z+i)) (subOK : Fits (n+z-i)) :
    Eval restore (answer "+" id here there last) m (.num (n+z+i)) m ∧
    Eval restore (answer "-" id here there last) m (.num (n+z-i)) m := by
  have sum : Source.Reads restore (Source.Access m)
      (.binary (pos here) "+" (get "d9" here) (get id there)) (n+z) :=
    Source.Reads.add rfl ⟨rfl,rfl,rfl⟩ (Source.Reads.localInt hx lx)
      (Source.Reads.localInt hy ly) sumOK
  have count : Source.Reads restore (Source.Access m) (get "d10" last) i :=
    Source.Reads.localInt hi li
  exact ⟨Source.Reads.add (i := pos here) rfl ⟨rfl,rfl,rfl⟩ sum count addOK m (fun _ _ h => h),
    Source.Reads.sub (i := pos here) rfl ⟨rfl,rfl,rfl⟩ sum count subOK m (fun _ _ h => h)⟩

def initialized := normal {caller 2 with right := some (integer 41 "d11")} 40

theorem returned_from {bx bi : Block}
    (hx : HasInt (normal (caller 2) 40) x bx 40) (hi : HasInt (normal (caller 2) 40) counter bi 2) :
    To restore (Guard.resume (caller 2) 40 1 0 continuation []) (.final (.normal 83)) := by
  have x_live : HasInt initialized x bx 40 := hx.transport rfl rfl
  have i_live : HasInt initialized counter bi 2 := hi.transport rfl rfl
  have result : Eval restore ordinary initialized (.num 83) initialized :=
    (calculate (y := addr 3) (z := 41) rfl x_live.load rfl rfl rfl i_live.load
      (by cpp_range) (by cpp_range) (by cpp_range)).1
  refine chain (initInt (out := initialized) rfl) (chain (ret result) ?_)
  exact chain (jumpScope rfl) (chain bypass (chain (leave rfl) (mainReturn rfl)))

theorem returned : To restore (Guard.resume (caller 2) 40 1 0 continuation []) (.final (.normal 83)) :=
  returned_from (x_at_call.transport rfl rfl) (counter_at_call.transport rfl rfl)

def catchMem : Memory :=
  ⟨(thrown (caller 2) 40).leave.blocks.push (some (integer 41)),
    [{names := [("d12",addr 12)], owned := [12]},outer,{}]⟩

theorem caught_from {bx bi : Block}
    (hx : HasInt (thrown (caller 2) 40) x bx 40) (hi : HasInt (thrown (caller 2) 40) counter bi 2)
    (exception : (thrown (caller 2) 40).load ex.loc = .ok (.num 41)) :
    To restore (Guard.resume (caller 2) 40 0 1 continuation []) (.final (.normal 79)) := by
  have x_live : HasInt catchMem.enter x bx 40 := hx.transport rfl rfl
  have i_live : HasInt catchMem.enter counter bi 2 := hi.transport rfl rfl
  have result : Eval restore handler catchMem.enter (.num 79) catchMem.enter :=
    (calculate (y := addr 12) (z := 41) rfl x_live.load rfl rfl rfl i_live.load
      (by cpp_range) (by cpp_range) (by cpp_range)).2
  have preserved : (thrown (caller 2) 40).leave.load ex.loc = .ok (.num 41) := exception
  refine chain (propagate rfl rfl) (chain (catchInt (out := catchMem) rfl preserved rfl) ?_)
  refine chain Arguments.block (chain (ret result) (chain (jumpScope rfl) (chain (jumpScope rfl) ?_)))
  exact chain (endCaught rfl) (chain (jumpScope rfl) (mainReturn rfl))

theorem caught : To restore (Guard.resume (caller 2) 40 0 1 continuation []) (.final (.normal 79)) :=
  caught_from (x_at_call.transport rfl rfl) (counter_at_call.transport rfl rfl) rfl

end RestoreClient

/-- Both continuations consume the same contract. The one recorded
destructor entry precedes the result expression or the handler. -/
theorem restore_main (attempt : Guard.Attempt) : Branches restore (initial restore)
    (fun w s => w = [event] ∧ (s = .final (.normal 79) ∨ s = .final (.normal 83))) := by
  refine restore_via (fun s => Branches restore s _) (fun _ _ h rest => h.cont rest)
    (fun _ _ _ _ _ _ h => .next h) ?_
  intro order args cases
  have n : Fits 40 := by unfold Fits; decide
  have zero : Fits 0 := by unfold Fits; decide
  have one : Fits 1 := by unfold Fits; decide
  rcases cases with h | h
  · exact ((attempt _ _ _ _ _ _ _ _ _ h handler_available n (by decide) zero one).trans caught).close
      ⟨rfl,.inl rfl⟩
  · exact ((attempt _ _ _ _ _ _ _ _ _ h handler_available n (by decide) one zero).trans returned).close
      ⟨rfl,.inr rfl⟩

end Theseus.Logic

noncomputable section
namespace Theseus.Logic.RestoreClient
open Iris Iris.BI Guard
local bi (IProp CppGF)

def purePost (φ : Word → Outcome → Prop) : Post := fun w o => iprop(⌜φ w o⌝)

theorem start_locals (γ : GName) :
    initialWorld γ (initial restore) ⊢
      |==> (world γ ((caller 0).mem 40) ∗ point γ x 0 40 ∗ point γ counter 0 0) := by
  have start := start_two (γ := γ) (x_during 0) (counter_during 0) separate
  rw [show ((caller 0).cell 40).generation = 0 from rfl,
      show (counterBlock 0).generation = 0 from rfl] at start
  rw [entry_eq]
  exact start

private theorem finishPath {s : State} {n : Int} {φ : Word → Outcome → Prop}
    (path : To restore s (.final (.normal n))) (ok : φ [Guard.event] (.normal n)) :
    ⊢ wp restore s [Guard.event] (purePost φ) := by
  apply To.wp path
  apply wp_end
  unfold purePost
  iintro -
  ipureintro
  exact ok

/-- The proof at dispatch sees both possible argument tuples, the
restored declaration order and the two permissions issued by main. -/
def AtCall (γ : GName) (φ : Word → Outcome → Prop) : Prop :=
  ∀ (order : List Nat) (args : Stack),
    gather order args = ([.loc x,.num 0,.num 1], []) ∨
      gather order args = ([.loc x,.num 1,.num 0], []) →
    world γ ((caller 2).mem 40) ∗ point γ x 0 40 ∗ point γ counter 0 2 ⊢
      wp restore (.live (.invoke callInfo fn order :: continuation) args ((caller 2).mem 40))
        [] (purePost φ)

theorem begin_main {γ : GName} {φ : Word → Outcome → Prop}
    (issue : initialWorld γ (initial restore) ⊢
      |==> (world γ ((caller 2).mem 40) ∗ point γ x 0 40 ∗ point γ counter 0 2))
    (atCall : AtCall γ φ) :
    initialWorld γ (initial restore) ⊢ wp restore (initial restore) [] (purePost φ) := by
  refine restore_via (fun s => iprop(world γ {} ⊢ wp restore s [] (purePost φ)))
    (fun _ _ path tail => To.wp path tail)
    (fun _ _ _ _ _ _ orders => wp_call_orders orders) ?_
  intro order args gathered
  exact issue.trans ((bupd_mono (atCall order args gathered)).trans wp_update)

variable {bx bi : Block} {φ : Word → Outcome → Prop}

theorem finish_return
    (hx : HasInt (normal (caller 2) 40) x bx 40) (hi : HasInt (normal (caller 2) 40) counter bi 2)
    (ok : φ [event] (.normal 83)) :
    ⊢ wp restore (Logic.resume continuation [] (.value (.num (40+1))) (normal (caller 2) 40))
      ([] ++ [event]) (purePost φ) :=
  finishPath (returned_from hx hi) ok

theorem finish_catch
    (hx : HasInt (thrown (caller 2) 40) x bx 40) (hi : HasInt (thrown (caller 2) 40) counter bi 2)
    (exception : (thrown (caller 2) 40).load ex.loc = .ok (.num 41))
    (ok : φ [event] (.normal 79)) :
    ⊢ wp restore (Logic.resume continuation [] (.raised ex) (thrown (caller 2) 40))
      ([] ++ [event]) (purePost φ) :=
  finishPath (caught_from hx hi exception) ok

theorem observed_post {p : Program} {w : Word} {o : Outcome}
    (proof : ∀ γ, initialWorld γ (initial p) ⊢ wp p (initial p) [] (purePost φ))
    (walk : RollbackTrace.Walk p .all (initial p) w (.final o)) : φ w o :=
  closed_post proof walk .rfl

end Theseus.Logic.RestoreClient
