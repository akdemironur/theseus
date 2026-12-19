import Theseus.Library.Ring.Access
import Theseus.Logic.ManyRules

/-! The two constrained overloads receive distinct argument categories.
Both dispatch to full() before choosing the metadata update. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

inductive Overload where
  | lvalue
  | rvalue

namespace Overload

def name : Overload → String
  | .lvalue =>
      "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9push_backILb1ETnNSt9enable_ifIXT_EiE4typeELi0EEEvRKi"
  | .rvalue =>
      "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9push_backILb1ETnNSt9enable_ifIXT_EiE4typeELi0EEEvOi"

def param : Overload → String
  | .lvalue => "d10"
  | .rvalue => "d11"

def arg (form : Overload) (d : Addr) := Method.Arg.ref form.param d

def test : Overload → String
  | .lvalue => "721:14"
  | .rvalue => "731:14"

def shift : Overload → String
  | .lvalue => "721:24"
  | .rvalue => "731:24"

def grow : Overload → String
  | .lvalue => "722:24"
  | .rvalue => "732:24"

def dest : Overload → String
  | .lvalue => "724:9"
  | .rvalue => "734:9"

open Source

def value : Overload → Expr
  | .lvalue => Source.readVar "724:19" "d10" .int
  | .rvalue =>
    .cast (info "734:19" .int) "LValueToRValue"
      (.cast (info "734:19" .int .xvalue) "NoOp" (.var (info "734:30" .int .lvalue) "d11"))

def mutator (site fn : String) : Stmt :=
  .block [.eval (.call (info site .void) fn [address site])]

def check (form : Overload) : Expr :=
  .call (info form.test .bool) fullName [constAddress form.test]

def branch (form : Overload) : Stmt :=
  .branch form.check (mutator form.shift rotateName) (mutator form.grow incrementBackName)

def save (form : Overload) : Stmt :=
  .eval (.binary (info form.dest .int .lvalue) "="
    (.call (info form.dest .int .lvalue) backRefName [address form.dest]) form.value)

def function (form : Overload) : Func :=
  ⟨form.name,[⟨"this",.ptr (.record ringName),false⟩,⟨form.param,.int,true⟩],.void,
    .seq [.block [form.branch,form.save]],true⟩

def selected (form : Overload) (q : Buffer Int) : Stmt :=
  if q.count = q.capacity then mutator form.shift rotateName else mutator form.grow incrementBackName

abbrev body (form : Overload) (s : Site) (d : Addr) (m : Memory) (count : Nat) :=
  nested s.loc (form.arg d) m count

variable {p : Program} {s : Site} {d : Addr} {m : Memory} {q : Buffer Int} {b f : Block}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {g count : Nat} {x : Int}

theorem distinct (form : Overload) : (form.arg d).distinct := by
  change form.param ≠ "this"
  cases form <;> decide

theorem push_def (form : Overload) (link : Header.Linked library p) :
    p.funcs.find? (·.name == form.name) = some form.function := by
  cases form <;> exact link.function rfl

theorem load (form : Overload) (target : Slot m d f g .int .live (.num x)) :
    let mid := form.body s d m count
    Eval p form.value mid (.num x) mid := by
  have name : (form.body s d m count).lookup form.param = .ok (.loc d) := Method.ref
  have slot : Slot (form.body s d m count) d f g .int .live (.num x) :=
    Method.slot_pad (Method.slot target)
  cases form with
  | lvalue => exact eval_read (Eval.var name) slot (by intro e; cases e)
  | rvalue =>
    exact eval_read (Eval.cast (Eval.var name) (by decide) rfl) slot (by intro e; cases e)

theorem entry (form : Overload) (link : Header.Linked library p)
    (h : Receiver m s.loc b ringName) (target : Slot m d f g .int .live (.num x))
    (hd : gather order stack = ([.ptr s.loc,.loc d],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i form.name order :: k) stack m)
      (.live (.exec form.branch :: .exec form.save :: exitCode form.name .void k)
        vs (form.body s d m 0)) := by
  refine (Method.enter_checked (arg := form.arg d) (cls := ringName)
    (code := .seq [.block [form.branch,form.save]]) (result := .void) (barrier := true)
    (by cases form <;> rfl) (form.push_def link) (phase _ _) h.runtime space ⟨f,target.element⟩
    h.mostDerived h.checkCall h.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem select (form : Overload) (link : Header.Linked library p)
    (r : Readable s m q b) (phase : Object.Ordinary k) (space : m.blocks.size+2 ≤ 2^31) :
    To p (.live (.exec form.branch :: k) vs (form.body s d m 0))
      (.live (.exec (form.selected q) :: k) vs (form.body s d m 1)) := by
  let yes := Instr.exec (mutator form.shift rotateName)
  let no := Instr.exec (mutator form.grow incrementBackName)
  let test := Instr.choose form.check.info [yes] [no]
  let mid := form.body s d m 0
  have after : Readable s mid q b := r.inside
  have room : mid.blocks.size + 1 ≤ 2^31 := by
    simpa [mid,body,nested,Memory.enter,Method.padded_size,Method.frame_size,arg,Method.Arg.cost]
      using space
  refine To.step (u := .live (.eval form.check :: test :: k) vs mid) rfl rfl ?_
  refine Arguments.call1.trans ?_
  refine (r.receiver.constAddress (arg := form.arg d) (n := 0) r.direct form.distinct
    form.test _ _).trans ?_
  refine (full link after.receiver after.size after.cap _ [0] (.ptr s.loc :: vs) vs
    (test :: k) rfl (fun m v => phase m v) room).trans ?_
  by_cases eq : q.count = q.capacity
  · rw [selected,ite_eq_left eq,eq,beq_self_eq_true]
    exact To.choose (b := true) rfl
  · have ne : ((q.count : Int) == (q.capacity : Int)) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    rw [selected,ite_eq_right eq,ne]
    exact To.choose (b := false) rfl

end Overload
end Theseus.Library.Ring
