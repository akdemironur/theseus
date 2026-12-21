import Theseus.Framework.Residual

/-! Preserve every row of a checked selector under literal-prefix linkage.
    Function position and body come from the linked occurrence. Uniqueness
    must hold in the whole executable, including the appended declarations. -/
namespace Theseus.Framework.Residual

variable {h p : Program} {q : Site} {s : Stmt} {qs : List Site} {rs : List Row}

theorem linkedStatement (link : Header.Linked h p) (read : statement h q = some s) :
    statement p q = some s := by
  obtain ⟨_,a,_⟩ := selected ``statement read
  let b := a.link link
  have name := b.decl.name.trans b.spelling
  have mem : q.key ∈ p.funcs.map Func.name :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? b.selected,name⟩
  have count := link.uniqueFuncs.count_of_mem mem
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at count
  change (p.funcs.filter (·.name == q.key)).length = 1 at count
  have resolved : (Occurrence.Node.stmt b.decl.fn.body).atPath q.path = some (.stmt s) := b.resolves
  simp [statement,Revalidate.focus,b.selected,name,count,resolved,guard]

private theorem specialize_cons (bound : (q :: qs).length ≤ 8) :
    specialize p (q :: qs) = (do
      let r ← selectRow p q
      let rest ← specialize p qs
      return r :: rest) := by
  have small : qs.length ≤ 8 := Nat.le_trans (Nat.le_succ _) bound
  unfold specialize
  rw [ite_eq_left bound]
  simp only [small, ↓reduceIte]
  rfl

theorem linkedRows (link : Header.Linked h p) (built : specialize h qs = some rs) :
    specialize p qs = some rs := by
  induction qs generalizing rs with
  | nil => exact built
  | cons q qs ih =>
    have bound := (complete built).1
    rw [specialize_cons bound] at built ⊢
    obtain ⟨r,pick,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨s,src,shape⟩ := Option.bind_eq_some_iff.mp pick
    rw [selectRow, linkedStatement link src, Option.bind_some, shape, ih more]
    exact eq

end Theseus.Framework.Residual
