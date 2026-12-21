import PropagationCases
import Theseus.Logic.IndexedRules
import Theseus.Logic.ReturnRules

/-! The new header has a signed reference cursor and a stable limit.
Use arbitrary signed initial values including negative starts and a
threshold already reached. An excessive threshold is a proof residual
even if an individual call would not take the offending path. -/
namespace Theseus.Tests.PropagationStride
open Framework Framework.VC Framework.Propagation PropagationCases StrideSource
open Logic Logic.Indexed

structure Domain where
  initial : Int
  limit : Int
  cursor : Addr
  target : Addr
  generation : Nat
  epoch : Nat
  low : Fits initial
  high : Fits limit
  margin : limit ≤ 2147483645
  apart : cursor.block ≠ target.block

def length (d : Domain) := (d.limit-d.initial).toNat
def answer (d : Domain) := d.initial + 3*(((length d + 2)/3 : Nat) : Int)
def value (d : Domain) (a : Point) := d.initial + (a.x : Int)

structure At (d : Domain) (x : Int) (m : Memory) : Prop where
  current : m.lookup "d0" = .ok (.loc d.cursor)
  target : m.lookup "d1" = .ok (.loc d.target)
  cursor : ∃ b, Slot m d.cursor b d.generation .int .live (.num x)
  limit : ∃ b, Slot m d.target b d.epoch .int .live (.num d.limit)

structure Frame (d : Domain) (m out : Memory) : Prop where
  write : Changes m out 0 (· = d.cursor.block)
  others : ExceptKey (cellKey d.cursor) (Indexed.Valid m) (Indexed.Valid out)

def test := cpp_select% (Part.test strideSite.statement)
def step := cpp_select% (Part.statement strideSite.statement 0)
def literalSite := "tests/framework/synthesis/PropagationStride.hpp:5:16"

variable {m : Memory} {d : Domain} {x : Int} {k : Code} {vs : Stack}

theorem inspect (h : At d x m) :
    OrdinaryEval program test m (boolean (decide (x < d.limit))) m :=
  .plain (Eval.binary (eval_read (Eval.var h.current) h.cursor.choose_spec (by simp))
    (eval_read (Eval.var h.target) h.limit.choose_spec (by simp)) rfl rfl rfl rfl)

theorem add (h : At d x m) (safe : Fits (x + 3)) :
    ∃ out, CheckedExec program step m out ∧ At d (x+3) out ∧ Frame d m out := by
  obtain ⟨b,left⟩ := h.cursor
  obtain ⟨c,right⟩ := h.limit
  let out := put m d.cursor b (.num (x+3))
  have cell : Slot m.enter d.cursor b d.generation .int .live (.num x) :=
    left.transport rfl left.runtime
  have lit : Eval program (.lit (Recurrence.r literalSite) 3) m.enter (.num 3) m.enter := by
    have eq : literal (Recurrence.r literalSite) 3 = .num 3 := by
      change convert .int 3 = _
      simp [convert,Ty.modulus,Ty.bits,Ty.signed,show (Ty.int == Ty.bool) = false by rfl]
    rw [← eq]
    exact Eval.lit
  refine ⟨out,?_,⟨h.current,h.target,⟨_,left.after trivial⟩,c,
      right.transport (by simp [out,put,d.apart]) right.runtime⟩,
    Changes.write left _ rfl,left.preserves _⟩
  intro rest stack _
  refine Arguments.block.trans ?_
  refine (Exec.discard (eval_increase rfl lit (Eval.var h.current) cell safe) _ _).trans ?_
  exact Arguments.leave (m := out.enter) rfl

def plan (mode : Method) (d : Domain) (m : Memory) : Plan Point Int where
  valid a _ := a.size = length d ∧ holds (proposal .stride mode).facts a
  footprint a u := At d (value d a) u ∧ Frame d m u
  rank := rank
  slots _ := 0
  value _ := answer d
  tested a u flag v := flag = decide (value d a < d.limit) ∧ v = u
  move a u _ b w := b = move (profile .stride) a ∧ At d (value d b) w ∧ Frame d u w

theorem guard {a : Point} (eq : a.size = length d) (go : value d a < d.limit) :
    allowed (profile .stride) a .back := by
  change a.x < a.size
  unfold value at go
  unfold length at eq
  omega

theorem safe {a : Point} (go : value d a < d.limit) : Fits (value d a + 3) := by
  have low := d.low
  have high := d.margin
  unfold value at *
  unfold Fits at *
  omega

theorem traverse (mode : Method) (h : At d d.initial m) (room : m.blocks.size ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal program strideSite.statement m k vs (answer d) 0
      (At d) (fun _ => Frame d m) := by
  have ok := PropagationCases.checked .stride mode
  refine Plan.run (test := test) (step := step) strideSite (plan mode d m)
    (start (length d)) rfl phase ⟨rfl,ok.init _⟩
    ⟨by simpa [value,start] using h,⟨Changes.refl _ _,fun _ _ _ v => v⟩⟩ rfl rfl room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u current
    exact ⟨_,_,⟨rfl,rfl⟩,inspect current.owns.1⟩
  · intro a u v current
    obtain ⟨test,rfl⟩ := current.checked
    obtain ⟨out,run,next,frame⟩ := add current.owns.1 (safe (of_decide_eq_true test.symm))
    refine ⟨move (profile .stride) a,out,run,rfl,?_,frame⟩
    have eq : value d (move (profile .stride) a) = value d a + 3 := by
      change d.initial + ((a.x+3 : Nat) : Int) = d.initial + (a.x : Int) + 3
      omega
    rw [eq]; exact next
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact ⟨info.holds.1,(ok.step info.holds.2
      (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).1⟩
  · intro a u v b w info
    exact ⟨info.change.2.1,info.owns.2.write.trans info.change.2.2.write,fun j e ne entry =>
      info.change.2.2.others j e ne (info.owns.2.others j e ne entry)⟩
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact (ok.step info.holds.2 (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).2
  · intro _ _ _ _ _ info
    exact info.change.2.2.write.size
  · intro a u v info
    obtain ⟨stop,rfl⟩ := info.checked
    have limit : a.size = length d := info.holds.1
    have stride : a.x = 3*a.tick := (ok.read info.holds.2).stride
    have done : allowed (profile .stride) a .exhausted := by
      have g := of_decide_eq_false stop.symm
      change a.size ≤ a.x
      unfold length at limit
      unfold value at g
      omega
    have cap : a.x < a.size + 3 := (ok.stop info.holds.2 done).2.1
    have lower := (ok.stop info.holds.2 done).1
    have result : value d a = answer d := by unfold value answer; omega
    change At d (answer d) v
    exact result ▸ (show At d (value d a) v from info.owns.1)
  · intro a u v info
    exact info.checked.2.symm ▸ info.owns.2
  · intro a u v info
    exact congrArg (fun m : Memory => m.blocks.size) info.checked.2

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def owns (γ : GName) (d : Domain) (x : Int) := iprop(
  integer γ d.cursor d.generation x ∗ integer γ d.target d.epoch d.limit)

theorem rule (mode : Method) (γ : GName)
    (current : m.lookup "d0" = .ok (.loc d.cursor)) (target : m.lookup "d1" = .ok (.loc d.target))
    (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Rule γ program (.live (.exec strideSite.statement :: k) vs m)
      m (owns γ d d.initial) k vs (fun e out word =>
        iprop(⌜e = .fall ∧ word = [] ∧ Frame d m out⌝ ∗ owns γ d (answer d))) := by
  have read : heap γ m ∗ owns γ d d.initial ⊢ ⌜At d d.initial m⌝ := by
    unfold owns
    iintro ⟨W,C,T⟩
    ihave %left := Indexed.agreement $$ [$W $C]
    ihave %right := Indexed.agreement $$ [$W $T]
    ipureintro
    exact ⟨current,target,left,right⟩
  apply Rule.inspect read
  intro h
  obtain ⟨out,last,frame,_,_,run⟩ := traverse (vs := vs) mode h room phase
  refine Rule.lift (out := out) (exit := .fall) run ?_
  have update : heap γ m ∗ integer γ d.cursor d.generation d.initial ⊢ |==>
      (heap γ out ∗ integer γ d.cursor d.generation (answer d)) :=
    inventory.update frame.others (.element last.cursor.choose_spec)
  unfold owns
  iintro ⟨W,C,T⟩
  imod update $$ [$W $C] with ⟨W,C⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,frame⟩
end
#print axioms rule
end Theseus.Tests.PropagationStride
