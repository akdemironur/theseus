import Theseus.Logic.MainMode

/-! Key-based direct call rules for abstract integer cell effects.
    No mangling convention or function spelling is required. -/
namespace Theseus.Framework.Client
open Logic Logic.Source Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {id key x : String} {i j : Info} {m mid dest : Memory}
  {a d : Addr} {n z answer : Int} {ss : List Stmt} {b c : Block} {F : Kept}

/-- The argument is loaded after result storage is reserved. The user's
    effect fixes its final value and returns the same ownership generation.
    The rest of the caller gets that cell together with its disjoint frame. -/
theorem direct (spec : RefEffect p key n z)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (init : (putInt mid a b z).initScalar d (.num z) = .ok dest)
    (rest : Resume p dest a b.generation z F ss answer) (γ : GName) :
    world γ mid ∗ point γ a b.generation n ∗ F.resource γ ⊢
    wp p (.live (code (.seq [.decl ⟨id,.int,false⟩
      (.call i key [.var j x])] :: ss)) [] m) [] (results (· = answer) (fun _ => False)) := by
  let tail := Instr.initLocal i ⟨id,.int,false⟩ d :: code ss
  have step : To p (.live (code (.seq [.decl ⟨id,.int,false⟩
      (.call i key [.var j x])] :: ss)) [] m)
      (.live (.invoke i key [0] :: tail) [.loc a] mid) :=
    To.compose Arguments.seq (To.compose (Arguments.declCall reserve)
      (To.compose Arguments.call1 (Eval.var arg _ _)))
  apply To.wp step
  cpp_call (spec γ i tail [] mid a _) with (F.resource γ)
  intro exit store events
  unfold intPost
  iintro ⟨W,⟨%fact,X⟩,R⟩
  obtain ⟨rfl,⟨block,hx,rfl⟩,rfl⟩ := fact
  have heq := hx.unique live
  subst block
  simp only [resume, List.nil_append, tail]
  ihave W := init_world init $$ W
  iapply To.wp (Arguments.initInt (i := i) (id := id) init) (rest γ) $$ [$W $X $R]

theorem useEffect (spec : RefEffect p key n z)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (init : (putInt mid a b z).initScalar d (.num z) = .ok dest)
    (rest : Resume p dest a b.generation z Kept.empty ss answer) :
    Main p m (.seq [.decl ⟨id,.int,false⟩ (.call i key [.var j x])] :: ss) answer := by
  intro γ
  refine (start_one live).trans ((bupd_mono ?_).trans wp_update)
  iintro ⟨W,X⟩
  iapply direct (i := i) (j := j) spec reserve arg live init rest γ
  iframe
  exact .rfl

theorem frameEffect (spec : RefEffect p key n z) (f : Local)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (framed : HasInt mid f.addr c f.value)
    (ne : a.block ≠ f.addr.block)
    (init : (putInt mid a b z).initScalar d (.num z) = .ok dest)
    (rest : Resume p dest a b.generation z (Kept.localInt f c.generation (point_represents _))
      ss answer) :
    Main p m (.seq [.decl ⟨id,.int,false⟩ (.call i key [.var j x])] :: ss) answer := by
  intro γ
  exact (start_two live framed ne).trans ((bupd_mono
    (direct spec reserve arg live init rest γ)).trans wp_update)

theorem resumeEffect {g : Nat} {v : Int} (spec : RefEffect p key v z) (value : n = v)
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,d))
    (runtime : mid.constantFloor = none)
    (arg : mid.lookup x = .ok (.loc a))
    (live : HasInt mid a b n)
    (same : b.generation = g)
    (init : (putInt mid a b z).initScalar d (.num z) = .ok dest)
    (rest : Resume p dest a g z F ss answer) :
    Resume p m a g n F (.seq [.decl ⟨id,.int,false⟩ (.call i key [.var j x])] :: ss) answer := by
  subst v g
  intro γ
  have keep : world γ m ⊢ world γ mid := by
    apply world.transport
    intro j b n h
    exact h.transport (Memory.reserveLocal_preserves reserve h.bound) runtime
  iintro ⟨W,X,R⟩
  ihave W := keep $$ W
  iapply direct (i := i) (j := j) spec reserve arg live init rest γ $$ [$W $X $R]

macro "cpp_effect " spec:term " framing " f:term : tactic =>
  `(tactic| refine frameEffect $spec $f rfl rfl
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide) rfl ?_)

macro "cpp_effect " spec:term : tactic =>
  `(tactic| first
    | refine useEffect $spec rfl rfl
        ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ?_
    | refine resumeEffect $spec (by rfl) rfl rfl rfl
        ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_)

end Theseus.Framework.Client
