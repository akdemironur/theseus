import Theseus.Library.Search.CursorState
import Theseus.Library.Search.Window

/-! Binding two references and introducing one or two iterator names
preserves both lookups. No expression sites or loop code are needed. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed

structure Bound {d : Template} (w : Window d) (n : Names) (m : Memory) : Prop where
  values : m.lookup n.values = .ok (.loc w.base)
  range : m.lookup n.range = .ok (.loc w.range)

variable {d : Template} {w : Window d} {p : Program} {m : Memory} {n : Names}
  {t : Ty} {id : String} {b : Block} {i : Nat} {x : Int} {mode : Mode} {extra : Nat}

theorem Bound.pad (h : Bound w n m) : Bound w n (Method.padded m extra) := ⟨h.values,h.range⟩

def params (w : Window d) (n : Names) (m : Memory) : Memory :=
  ⟨m.blocks,{names := [(n.range,w.range),(n.values,w.base)]} :: m.scopes⟩

def localFrame (w : Window d) (n : Names) (m : Memory)
    (bs : Array (Option Block)) (sc : Scope) : Memory :=
  ⟨bs,sc :: (params w n m).scopes⟩

theorem Names.Fresh.bind (h : n.Fresh) (site : Scope) (bs : Array (Option Block))
    (clear : site.names.lookup n.values = none) (apart : site.names.lookup n.range = none) :
    Bound w n (localFrame w n m bs site) := by
  have neq : n.values ≠ n.range :=
    fun eq => (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  constructor <;>
    simp [localFrame,params,Memory.lookup,List.findSome?,clear,apart,List.lookup,
      beq_eq_false_iff_ne.mpr neq] <;> rfl

theorem Names.Fresh.facts {n : Names} (h : n.Fresh) :
    n.values ≠ n.range ∧ n.values ≠ n.it ∧ n.values ≠ n.stop ∧ n.range ≠ n.it ∧
      n.range ≠ n.stop ∧ n.it ≠ n.stop := by
  have distinct := h.distinct
  simp at distinct
  exact ⟨distinct.1.1,distinct.1.2.1,distinct.1.2.2,distinct.2.1.1,
    distinct.2.1.2,distinct.2.2⟩

theorem Names.Fresh.pair {d : Template} {w : Window d} {n : Names} {m : Memory}
    {bs : Array (Option Block)} {sc : Scope} {a b : Addr}
    (h : n.Fresh) (names : sc.names = [(n.stop,b),(n.it,a)]) :
    Bound w n (localFrame w n m bs sc) := by
  obtain ⟨_,vi,vs,ri,rs,_⟩ := h.facts
  apply h.bind
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr vi,beq_eq_false_iff_ne.mpr vs]
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr ri,beq_eq_false_iff_ne.mpr rs]

theorem Names.Fresh.single {d : Template} {w : Window d} {n : Names} {m : Memory}
    {bs : Array (Option Block)} {sc : Scope} {a : Addr}
    (h : n.Fresh) (names : sc.names = [(n.it,a)]) :
    Bound w n (localFrame w n m bs sc) := by
  obtain ⟨_,vi,_,ri,_,_⟩ := h.facts
  apply h.bind
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr vi]
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr ri]

variable {d : Template} {w : Window d} {p : Program} {m : Memory} {n : Names}
  {mode : Mode} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {j count : Nat} {v : Value}

theorem finish_call :
    To p (.live (.jump .ret :: .endCall (d.fn mode) .uint :: k) (v::vs)
        (Method.padded (params w n m) count))
      (.live k (v::vs) (Method.padded m count)) := by
  refine To.step (u := .live (.leave :: k) (v::vs) (Method.padded (params w n m) count))
    rfl rfl ?_
  exact Arguments.leave rfl

end Theseus.Library.Search
