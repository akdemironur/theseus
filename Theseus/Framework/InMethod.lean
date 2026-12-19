import Theseus.Framework.NestedCall
import Theseus.Logic.ManyRules

namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

def InMethod (d : Definition p) (cls : String) (a : Addr) (arg : Arg)
    (ss : List Stmt) (m out : Memory) (v : Value) (cost spent : Nat) :=
  ∀ k vs, Object.Ordinary k →
    To p (.live (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k)
      vs (padded (body cls a arg m) spent))
      (.live k (v :: vs) (padded out cost))

namespace InMethod
variable {p : Program} {d : Definition p} {m mid out : Memory} {ss : List Stmt}
  {a other : Addr} {b c : Block} {cls id : String} {arg : Arg} {e : Expr}
  {i j k l : Info} {n count spent : Nat} {v w : Value}

theorem enter (d : Definition p) (arg : Arg) (root : Direct m a b cls)
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      d.fn.result,.seq [.block ss],true⟩) (plain : isVirtual d.key = false)
    (active : b.phase = .live ∨ b.phase = .destroying) (valid : arg.valid m)
    (enough : arg.cost ≤ n)
    (exec : ∀ _ : m.blocks.size + n ≤ 2^31, InMethod d cls a arg ss m out v n 0) :
    OrdinaryEffect p d.key a arg.values m out v n := by
  intro i order stack k vs gathered ordinary room
  have defn := d.found
  rw [shape] at defn
  refine (enter_checked (arg := arg) plain defn (ordinary _ _) root.runtime (by omega) valid
    root.mostDerived (root.checkCall active) root.recordName gathered).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (exec room _ _ ordinary))

theorem branch {flag : Bool} {yes no : Stmt}
    (test : Eval p e (padded (body cls a arg m) spent) (boolean flag)
      (padded (body cls a arg m) spent))
    (tail : InMethod d cls a arg ((if flag then yes else no) :: ss) m out v n spent) :
    InMethod d cls a arg (.branch e yes no :: ss) m out v n spent := by
  intro k vs ordinary
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  let rest := ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k
  refine To.step (u := .live (.eval e :: choice :: rest) vs (padded (body cls a arg m) spent))
    rfl rfl ?_
  refine (test _ _).trans ?_
  cases flag
  · exact (To.choose (b := false) rfl).trans (tail _ _ ordinary)
  · exact (To.choose (b := true) rfl).trans (tail _ _ ordinary)

theorem skip (tail : InMethod d cls a arg ss m out v n spent) :
    InMethod d cls a arg (.skip :: ss) m out v n spent :=
  fun k vs ordinary => (Exec.skip _ _).trans (tail k vs ordinary)

def branchScope (cls : String) (a : Addr) (arg : Arg) (spent : Nat) :=
  (((Extension.call cls a arg).thenDo .scope).thenDo (.holes spent)).thenDo .scope

theorem ordinaryBody {k : Code} (ordinary : Object.Ordinary k) (ss : List Stmt) :
    Object.Ordinary (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k) := by
  induction ss with
  | nil => exact fun _ _ => ordinary _ _
  | cons _ _ ih => exact fun _ _ => ih _ _

theorem braced (step : Nested p (branchScope cls a arg spent) e m mid w count)
    (tail : InMethod d cls a arg ss mid out v n (spent+count)) :
    InMethod d cls a arg (.block [.eval e] :: ss) m out v n spent := by
  intro k vs ordinary
  let rest := ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result :: .barrier :: k
  have active : Object.Ordinary (.drop :: .leave :: rest) :=
    fun m v => ordinaryBody (d := d) ordinary ss m v
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval e :: .drop :: .leave :: rest) vs
    (padded (body cls a arg m) spent).enter) rfl rfl ?_
  refine (step.run _ _ active).trans ?_
  refine (Segment.one rfl rfl).trans ?_
  refine (To.leave rfl).trans ?_
  have after := tail k vs ordinary
  rw [← padded_add] at after
  exact after

theorem ret (cost : arg.cost = 1) (result : spent + 1 = n)
    (read : Eval p e (padded (body cls a arg m) spent) v (padded (body cls a arg m) spent)) :
    InMethod d cls a arg [.ret (some e)] m m v n spent := by
  intro k vs ordinary
  subst n
  refine (Arguments.ret read).trans ((Arguments.jumpScope rfl).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (padded (frame cls a arg m) spent)) rfl rfl ?_
  exact (Library.Method.leave_padded cost spent).trans (Segment.one rfl rfl)

end InMethod
end Theseus.Framework
