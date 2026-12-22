import Theseus.Framework.Revalidate

/-! A finite binder read for revalidated plans. Paths select ordinary local
    declaration statements in one definition. Compare complete parameters,
    including reference bits, before projecting to the coarser substitution
    used by a plan. Initializers, lexical scope and runtime ownership are
    separate checks of the consuming law. -/
namespace Theseus.Framework.Revalidate.BindingRead

structure Request where
  key : String
  pos : Nat
  locals : List (List Nat)

structure View where
  params : List Param
  signature : Signature
  locals : List Param
  deriving DecidableEq

def localAt (root : Occurrence.Node) (path : List Nat) : Option Param :=
  match root.atPath path with
  | some (.stmt (.decl x _)) => some x
  | _ => none

theorem localAt_some {root : Occurrence.Node} {path : List Nat} {x : Param}
    (h : localAt root path = some x) :
    ∃ e, root.atPath path = some (.stmt (.decl x e)) := by
  unfold localAt at h
  split at h
  · rename_i y e eq
    obtain rfl := Option.some.inj h
    exact ⟨e,eq⟩
  · contradiction

private def pack : List (Option Param) → Option (List Param)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (pack xs).map (x :: ·)

private theorem pack_some {xs : List (Option Param)} {ys : List Param} (h : pack xs = some ys) :
    xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x with
    | none => contradiction
    | some x =>
      obtain ⟨rest,ok,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih ok]
      rfl

def read (p : Program) (q : Request) : Option View := do
  let f ← focus p q.key q.pos []
  let xs ← pack (q.locals.map (localAt f.node))
  guard ((f.params ++ xs).map Param.id).Nodup
  return ⟨f.params,f.signature,xs⟩

variable {p : Program} {q : Request} {v : View}

/-- Every requested binding is recovered in order from the same uniquely
    selected definition. Missing paths, mismatched syntax and duplicate
    requested IDs cannot pass. -/
theorem sound (h : read p q = some v) :
    ∃ d : Definition p, d.key = q.key ∧ p.funcs[q.pos]? = some d.fn ∧
      p.funcs.filter (·.name == q.key) = [d.fn] ∧ d.signature = v.signature ∧
      d.fn.params = v.params ∧
      q.locals.map (localAt (.stmt d.fn.body)) = v.locals.map some ∧
      ((v.params ++ v.locals).map Param.id).Nodup := by
  cases pick : focus p q.key q.pos [] with
  | none => simp [read,pick] at h
  | some f =>
    cases get : pack (q.locals.map (localAt f.node)) with
    | none => simp [read,pick,get] at h
    | some xs =>
      by_cases distinct : ((f.params ++ xs).map Param.id).Nodup
      · simp [read,pick,get,guard,distinct,-List.map_append] at h
        subst v
        obtain ⟨atRoot,_,params,unique⟩ := focus_at .anonymous pick
        have body : Occurrence.Node.stmt atRoot.decl.fn.body = f.node :=
          Option.some.inj atRoot.resolves
        refine ⟨atRoot.decl,atRoot.spelling,atRoot.selected,unique,atRoot.signature,
          params,?_,distinct⟩
        rw [body]
        exact pack_some get
      · simp [read,pick,get,guard,distinct,-List.map_append] at h
        cases h

def View.substitution (v : View) : List (Option (String × Ty)) :=
  (v.params ++ v.locals).map fun x => some (x.id,x.ty)

/-- Raw substitution, computed independently from the program slot.
    A missing definition or local leaves a pending entry. -/
def substitution (p : Program) (q : Request) : List (Option (String × Ty)) :=
  match p.funcs[q.pos]? with
  | none => [none]
  | some f =>
    f.params.map (fun x => some (x.id,x.ty)) ++
      (q.locals.map (localAt (.stmt f.body))).map (Option.map fun x => (x.id,x.ty))

theorem projected (h : read p q = some v) : substitution p q = v.substitution := by
  obtain ⟨d,_,slot,_,_,params,locals,_⟩ := sound h
  simp [substitution,slot,params,locals,View.substitution,List.map_map,Function.comp_def]

/-- Check the old and current complete binder reads in addition to
    the final argument and trace. No resolution, proof, or branch result
    is a premise. The current substitution comes from the raw slot. -/
theorem «matches» {Δ : Type} {plan : Plan} {w : World Δ} {r : Plan.Receipt Δ plan} {old : Program}
    (before : read old q = some v)
    (same : read w.program q = read old q)
    (args : w.args = r.args)
    (actual : w.substitution = substitution w.program q)
    (recorded : r.substitution = v.substitution)
    (trace : plan.capture w = r.inputs) : Plan.Matches w r := by
  have now := actual.trans (projected (same.trans before))
  refine ⟨?_,args,now.trans recorded.symm,trace⟩
  intro x mem missing
  subst x
  simp [now,View.substitution] at mem

#print axioms localAt_some
#print axioms sound
#print axioms projected
#print axioms «matches»

end Theseus.Framework.Revalidate.BindingRead
