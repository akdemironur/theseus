import Theseus.Library.RefArray.ClientScript

/-! Materialize two earlier objects and any alias pattern over their
references. The first and last slots start on the two named objects,
respectively. Interior references can name either. -/
noncomputable section
namespace Theseus.Library.RefArray.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type}
def pick (x y : α) (u : Bool) := if u then y else x
def pattern (mid : List Bool) := ends false mid true

def File.ids (g : File) (mid : List Bool) := (pattern mid).map (pick g.lhs g.rhs)

structure Request (d : Template) (g : File) (mid : List Bool) (choice : Bool) : Prop where
  distinct : [g.lhs,g.rhs,g.array,g.obj].Nodup
  plain : arrayType d.type = false
  capacity : 0 < d.capacity ∧ d.capacity < 2^31
  length : (pattern mid).length = d.capacity
  index : (swapped g.tail.calls false mid true)[g.tail.j]? = some choice

def lender (f : Local) (E : Element α) (id : String) (x : α) :=
  E.live f.data.before x ∧ ¬ E.footprint x f.extent ∧
  ∀ b, (f.data.install b).lookup id = .ok (.loc (E.loc x))

structure Pair (f : Local) (E : Element α) (g : File) (x y : α) : Prop where
  left : lender f E g.lhs x
  right : lender f E g.rhs y
  nz : f.extent ≠ 0
  runtime : f.data.before.constantFloor = none
  names : f.data.id = g.array ∧ f.name = g.obj
  earlier : f.Earlier
  room : f.extent + 3 + g.tail.cost ≤ 2^31

variable {p : Program} {m : Memory} {d : Template} {f : Local} {g : File}
  {E : Element α} {V : View α} {x y : α} {mid : List Bool} {choice : Bool}
  {γ : GName} {Φ : Post}

theorem Request.names (r : Request d g mid choice) :
    g.lhs ≠ g.rhs ∧ g.lhs ≠ g.array ∧ g.rhs ≠ g.array ∧ g.array ≠ g.obj := by
  have h := r.distinct
  simp at h
  exact ⟨h.1.1,h.1.2.1,h.2.1.1,h.2.2⟩

theorem map_pattern (x y : α) (mid : List Bool) :
    (pattern mid).map (pick x y) = ends x (mid.map (pick x y)) y := by
  simp [pattern,ends,pick]

theorem Request.atIndex (r : Request d g mid choice) (x y : α) :
    (swapped g.tail.calls x (mid.map (pick x y)) y)[g.tail.j]? = some (pick x y choice) := by
  have all : ∀ (cs : List Call) (a b : Bool),
      swapped cs (pick x y a) (mid.map (pick x y)) (pick x y b) =
        (swapped cs a mid b).map (pick x y) := by
    intro cs
    induction cs with
    | nil => intro a b; simp [swapped,ends]
    | cons _ _ ih => intro a b; exact ih b a
  have order : swapped g.tail.calls x (mid.map (pick x y)) y =
      (swapped g.tail.calls false mid true).map (pick x y) := all g.tail.calls false true
  rw [order,List.getElem?_map,r.index]
  rfl

theorem Pair.select (pair : Pair f E g x y) (i : Bool) :
    lender f E (Caller.pick g.lhs g.rhs i) (Caller.pick x y i) := by
  cases i
  · exact pair.left
  · exact pair.right

theorem lender.item {x : α} {id pos varPos : String} (held : lender f E id x) (rt : f.data.before.constantFloor = none) (plain : arrayType d.type = false) (b : Block) :
    Eval p (item d id pos varPos) (f.data.install b) (.ptr (E.loc x)) (f.data.install b) := by
  have carry : E.live (f.data.install b) x := by
    refine E.preserve held.1 ?_ (show (f.data.install b).constantFloor = none from ?_)
    · intro j _ lt
      change j < f.data.blocks.size at lt
      simp [Automatic.Site.install,Automatic.Site.before,Array.getElem?_push,Nat.ne_of_lt lt]
    · exact rt
  let i := Info.mk d.ptr .prvalue pos
  let j := Info.mk d.type .lvalue varPos
  let m := f.data.install b
  have address := (E.project carry).address
  have op : unaryOp m i.ty "&" false (.loc (E.loc x)) = .ok (m,.ptr (E.loc x)) := by
    change unaryOp (f.data.install b) (.ptr d.type) "&" false _ = _
    cases eq : d.type <;> rw [eq] at plain <;> simp [arrayType] at plain
    all_goals simp [unaryOp,address,m,Bind.bind,Except.bind,Pure.pure,Except.pure]
  intro k vs
  refine To.step (u := .live (.eval (.var j id) :: .unary i "&" false :: k) vs m) rfl rfl ?_
  refine (Eval.var (p := p) (i := j) (held.2.2 b) _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "&" false k (.loc (E.loc x) :: vs) m] = _
  simp [applyUnary,pop,checked,op,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem Pair.clauses (pair : Pair f E g x y) (plain : arrayType d.type = false) (mid : List Bool) :
    Pointers.Clauses p f.data (g.items d (g.ids mid)) ((ends x (mid.map (pick x y)) y).map E.loc) := by
  rw [← map_pattern]
  unfold File.items File.ids
  generalize pattern mid = values
  suffices ∀ n : Nat, Pointers.Clauses p f.data
      (((values.map (pick g.lhs g.rhs)).zipIdx n).map
        (fun (id,j) => item d id (g.itemPos j) (g.varPos j)))
      ((values.map (pick x y)).map E.loc) from this 0
  induction values with
  | nil => intro n; exact .nil
  | cons i _ ih =>
    intro n
    exact .cons (fun b => (pair.select i).item pair.runtime plain b) (ih (n+1))

theorem Pair.initial (pair : Pair f E g x y) (spec : Spec p d V E)
    (req : Request d g mid choice) :
    Initial p f d E (ends x (mid.map (pick x y)) y) (g.items d (g.ids mid)) := by
  have room := pair.room
  have cap := req.capacity
  refine ⟨by rw [pair.names.1,pair.names.2]; exact req.names.2.2.2,
    pair.nz,pair.runtime,by omega,⟨cap.1,by omega⟩,⟨spec.type,?_,?_⟩,pair.clauses req.plain _⟩
  · rw [← map_pattern,List.length_map,req.length]
  · rw [← map_pattern]
    intro z mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨(pair.select a).1,(pair.select a).2.1⟩

theorem Request.fits (req : Request d g mid choice) : Fits g.tail.j := by
  have length : ∀ (cs : List Call) (x y : Bool),
      (swapped cs x mid y).length = (pattern mid).length := by
    intro cs
    induction cs with
    | nil => intro a b; simp [swapped,pattern,ends]
    | cons _ _ ih => intro a b; exact ih b a
  have bound := (List.getElem?_eq_some_iff.mp req.index).choose
  rw [length,req.length] at bound
  have := req.capacity
  unfold Fits; omega

def File.code (g : File) (d : Template) (mid : List Bool) (via : Option String) : Code :=
  (g.script d (g.ids mid) via).map Instr.exec ++ finish

theorem Pair.run (pair : Pair f E g x y) (spec : Spec p d V E) (setup : Setup p d V E)
    (req : Request d g mid choice) (done : Exit p f d g.tail.cost (E.value (pick x y choice)))
    (last : endProof p (E.value (pick x y choice)) Φ) :
    heap γ f.data.before ⊢ wp p (.live (g.code d mid E.via) [] f.data.before) [] Φ := by
  have run := execute (γ := γ) (arr := g.bracket) (loc := g.init) (useAt := g.decay)
    spec setup (pair.initial spec req) pair.earlier (req.atIndex x y) req.fits pair.room done last
  simpa only [script,Local.init,pair.names.1,pair.names.2,File.code,File.script,List.map_cons,
    List.cons_append] using run

end Theseus.Library.RefArray.Caller
