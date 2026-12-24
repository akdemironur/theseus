import Theseus.Logic.Rules

namespace Theseus.Logic

def bindRef (m : Memory) (id : String) (a : Addr) : Memory :=
  { m with scopes := {names := [(id,a)]} :: m.scopes }

theorem bind_reference {m : Memory} {a : Addr} {b : Block} {n : Int}
    (h : HasInt m a b n) (id : String) :
    bindParam m.enter ⟨id,.int,true⟩ (.loc a) = .ok (bindRef m id a) := by
  have elem : m.enter.element a = .ok b := h.element
  simp [bindParam, Memory.bind, elem, Bind.bind, Except.bind]
  rfl

theorem HasInt.bindRef {m : Memory} {a : Addr} {b : Block} {n : Int}
    (h : HasInt m a b n) (id : String) : HasInt (Logic.bindRef m id a).enter a b n :=
  ⟨h.nz,h.idx,h.present,h.ty,h.size,h.live,h.scalar,h.cells,h.runtime⟩

theorem lookup_ref (m : Memory) (id : String) (a : Addr) :
    (bindRef m id a).enter.lookup id = .ok (.loc a) := by
  simp [Memory.lookup, Memory.enter, bindRef, List.findSome?, List.lookup]
  rfl

theorem ref_entry {p : Program} {fn id : String} {body : Stmt}
    (defn : p.funcs.find? (·.name == fn) = some ⟨fn,[⟨id,.int,true⟩],.int,body,false⟩)
    (method : id ≠ "this") (direct : isVirtual fn = false)
    {m : Memory} {a : Addr} {b : Block} {n : Int} (h : HasInt m a b n)
    (i : Info) (k : Code) (vs : Stack) :
    To p (.live (.invoke i fn [0] :: k) (.loc a :: vs) m)
      (.live (.exec body :: .endCall fn .int :: k) vs (bindRef m id a)) := by
  refine Segment.one ?_ rfl
  change [(dispatch p (.invoke i fn [0]) k (.loc a :: vs) m).2] = _
  simp only [dispatch, direct, Bool.false_eq_true, ite_false]
  have hm : isMethod p fn = false := by
    simp [isMethod, direct, defn, method]
  have hg : gather [0] (.loc a :: vs) = ([.loc a],vs) := rfl
  have runtime : m.inConstant = false := by simp [Memory.inConstant, h.runtime]
  have enter : enterFunction p fn [.loc a] k vs m = .ok
      (.live (.exec body :: .endCall fn .int :: k) vs (bindRef m id a)) := by
    simp [enterFunction, defn, runtime, method, List.foldlM, bind_reference h id,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [invoke, hg, hm, defn, enter, checked]

end Theseus.Logic
