import tests.framework.lowering.Check

/-! Compare the declaration used by the condition with the operand of ++.
    A typed declaration can change owner without changing a single token
    of the emitted function. Resolve that proposal on each side. -/
namespace Theseus.Tests.Lowering.TickBinding
open Framework Framework.Lower

/-- The caller supplies the position. Both readers check the indexed key
    and singleton dispatch before reporting any occurrence. -/
def keyed (p : Program) (key : String) (pos : Nat) : Bool :=
  let hit := Binding.read p key
  decide (hit.functions.length = 1 ∧ hit.constant = false ∧
    (p.funcs[pos]?).map Func.name = some key)

/-- The condition binding, operand occurrence and two source points.
    Only the selected native tree determines the shape and identity here. -/
def native {p : Program} (root : Lean.Name) (d : Definition p)
    (pos index : Nat) (proposal : Binder) : Option (Lower.Read × Occurrence × String × String) :=
  if keyed p d.key pos then do
    let some row := selectionRead root d pos index | none
    let op : Occurrence := ⟨root,[index,1,2,0]⟩
    let some (.expr (.unary i "++" false (.var j id))) :=
      (Occurrence.Node.stmt d.fn.body).atPath op.path | none
    if i.ty == .int ∧ i.cat == .lvalue ∧ j.ty == .int ∧ j.cat == .lvalue ∧
       id = row.decl.id ∧ proposal = row.decl then
      some (row,op.child 0,i.atLoc,j.atLoc)
    else none
  else none

/-- On the input side the owner and raw child slots come from the typed
    reference. The emitted statements and expression paths are never read. -/
def typed (p : Program) (root : Lean.Name) (f : Fn) (pos : Nat) :
    Option (Lower.Read × Occurrence × String × String) :=
  if keyed p f.key pos then
    (loweringRead root f pos).bind fun row =>
      let t := f.loop.tick
      if t.lhs.decl = row.decl ∧ row.decl.path = [1,f.forIndex,0,0] then
        some (row,⟨root,[f.forIndex,1,2,0,0]⟩,t.site,t.lhs.site)
      else none
  else none

variable {p : Program} {root : Lean.Name} {f : Fn} {fld : Binder}
  {d : Definition p} {row : Lower.Read} {orders : List Lower.Order}

def observed (root : Lean.Name) (f : Fn) (row : Lower.Read) :
    Lower.Read × Occurrence × String × String :=
  (row,⟨root,[f.forIndex,1,2,0,0]⟩,f.loop.tick.site,f.loop.tick.lhs.site)

def tickHole (f : Fn) : Algorithm.Hole :=
  ⟨.advance,[f.forIndex,1,2,0],f.loop.tick.emit,0⟩

/-- A statement position for the initializer and expression positions for
    the load and the operand, all at the very same native definition. -/
structure Agreement (p : Program) (root : Lean.Name) (f : Fn)
    (d : Definition p) (row : Lower.Read) : Prop where
  dispatch : Binding.read p row.decl.owner = ⟨d.key,[d.fn],false⟩
  initializer : row.decl = f.loop.init.decl
  operand : f.loop.tick.lhs.decl = row.decl
  selected : native root d row.position f.forIndex f.loop.tick.lhs.decl =
    some (observed root f row)
  projected : typed p root f row.position = some (observed root f row)
  declSite : Nonempty (Occurrence.At p ⟨root,[f.forIndex,0,0]⟩ d.key d.signature row.position
    (.stmt (.decl f.loop.init.param f.loop.init.val.emit)))
  guardSite : Nonempty (Occurrence.At p row.useSite d.key d.signature row.position
    (.expr f.condLoad.term))
  operandSite : Nonempty (Occurrence.At p (observed root f row).2.1 d.key d.signature row.position
    (.expr (.var (intL f.loop.tick.lhs.site) row.decl.id)))

private theorem readSites (h : loweringRead root f row.position = some row) :
    row.decl = f.loop.init.decl ∧ row.useSite = ⟨root,f.condLoad.path⟩ := by
  unfold loweringRead at h
  cases e : f.loop.test.lhs with
  | literal => simp [e] at h
  | load s a =>
    cases a with
    | field => simp [e] at h
    | localInt x =>
      by_cases ok : x.decl = f.loop.init.decl ∧ x.decl.owner = f.key
      · simp only [e,guard,ite_eq_left ok] at h
        have h := Option.some.inj h
        have decl := congrArg Lower.Read.decl h.symm
        have useSite := congrArg Lower.Read.useSite h.symm
        exact ⟨decl.trans ok.1,useSite⟩
      · simp only [e,guard,ite_eq_right ok] at h
        contradiction

private theorem scopes (h : f.bound fld = true) :
    (f.loop.init.decl.owner = f.key ∧ f.loop.init.decl.path = [1,f.forIndex,0,0]) ∧
    f.loop.tick.lhs.decl = f.loop.init.decl := by
  simp only [Fn.bound, Bool.and_eq_true, decide_eq_true_eq] at h
  have head := h.1.1.1.1.1.1.1
  exact ⟨head.1.1.1.2,head.2⟩

private theorem initPath (g : Fn) :
    (Occurrence.Node.stmt g.emit.body).atPath [g.forIndex,0,0] =
      some (.stmt (.decl g.loop.init.param g.loop.init.val.emit)) := by
  cases g with
  | mk _ _ _ outer => cases outer <;> rfl

variable (c : Certificate p root f fld d row orders)
include c

private theorem keyedAt : keyed p f.key row.position = true := by
  have read : Binding.read p f.key = ⟨f.key,[f.emit],false⟩ := c.lookup.exactRead
  simp [keyed,read,c.position,d.name,c.owner]

private theorem tickPath :
    (Occurrence.Node.stmt d.fn.body).atPath [f.forIndex,1,2,0] = some (.expr f.loop.tick.emit) := by
  rw [c.selected]
  exact c.selection.site (tickHole f) (by exact List.mem_cons_of_mem _ List.mem_cons_self)

theorem agree : Agreement p root f d row := by
  obtain ⟨eq,site⟩ := readSites c.source
  obtain ⟨⟨owner,path⟩,tick⟩ := scopes c.scopes
  have operand := tick.trans eq.symm
  refine ⟨?_,eq,operand,?_,?_,?_,?_,?_⟩
  · rw [eq,owner,c.selected,c.owner]
    exact c.lookup.exactRead
  · have key : keyed p d.key row.position = true := c.owner.symm ▸ keyedAt c
    simp [native,key,c.native,tickPath c,Tick.emit,intL,operand,Occurrence.child,observed]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · simp [typed,keyedAt c,c.source,operand,eq,path,observed]
  · exact ⟨⟨d,rfl,c.position,rfl,by rw [c.selected]; exact initPath f⟩⟩
  · rw [site]
    exact ⟨c.condition⟩
  · have op := c.selection.atHole root d c.owner row.position c.position (tickHole f)
      (by exact List.mem_cons_of_mem _ List.mem_cons_self)
    have node : (Occurrence.Node.expr (tickHole f).term).edge 0 =
        some (.expr (.var (intL f.loop.tick.lhs.site) row.decl.id)) := by
      rw [← operand]
      rfl
    exact ⟨op.below node⟩

/-- Replace the owner in the typed increment reference alone. Retain
    the actual local ID, binder path, source point and current program. -/
def swap (g : Fn) (other : String) : Fn :=
  let t := g.loop.tick
  let lhs := {t.lhs with decl := {t.lhs.decl with owner := other}}
  {g with loop := {g.loop with tick := {t with lhs}}}

structure Rejected (p : Program) (root : Lean.Name) (f : Fn) (fld : Binder)
    (d : Definition p) (row : Lower.Read) (other : String) : Prop where
  sameEmission : (swap f other).emit = f.emit
  sameSchema : (swap f other).schema fld = f.schema fld
  stillSelected : Algorithm.Checked p ((swap f other).schema fld)
  guardNative : selectionRead root d row.position (swap f other).forIndex = some row
  guardTyped : loweringRead root (swap f other) row.position = some row
  nativeRejects :
    native root d row.position f.forIndex (swap f other).loop.tick.lhs.decl = none
  typedRejects : typed p root (swap f other) row.position = none
  noCertificate : ∀ root' fld' d' r' orders', ¬ Certificate p root' (swap f other) fld' d' r' orders'

theorem reject (other : String) (diff : other ≠ f.key) : Rejected p root f fld d row other := by
  have eq := (readSites c.source).1
  have owner := (scopes c.scopes).1.1
  have wrong : (swap f other).loop.tick.lhs.decl ≠ row.decl := by
    intro h
    have e := congrArg Binder.owner h
    rw [eq,owner] at e
    exact diff e
  refine ⟨rfl,rfl,c.selection,c.native,c.source,?_,?_,?_⟩
  · have key : keyed p d.key row.position = true := c.owner.symm ▸ keyedAt c
    simp [native,key,c.native,tickPath c,Tick.emit,wrong]
  · have read : loweringRead root (swap f other) row.position = some row := c.source
    have key : keyed p (swap f other).key row.position = true := keyedAt (f := f) c
    simp [typed,key,read,wrong]
  · intro _ _ _ _ _ bad
    exact wrong ((scopes bad.scopes).2.trans eq.symm)

omit c

theorem sumAgreement : Agreement program ``program sum sumDef sumRow := agree sumOK
theorem findAgreement : Agreement program ``program find findDef findRow := agree findOK

theorem sumSwapped : Rejected program ``program sum field sumDef sumRow find.key :=
  reject sumOK find.key (by decide)
theorem findSwapped : Rejected program ``program find field findDef findRow sum.key :=
  reject findOK sum.key (by decide)

/-- Evaluate the native reader alone. The unchanged condition read also
    demonstrates why a supplied table position must be checked. -/
theorem nativeVerdicts :
    native ``program sumDef 0 1 sum.loop.tick.lhs.decl = some (observed ``program sum sumRow) ∧
    native ``program findDef 1 0 find.loop.tick.lhs.decl = some (observed ``program find findRow) ∧
    native ``program sumDef 0 1 (swap sum find.key).loop.tick.lhs.decl = none ∧
    native ``program findDef 1 0 (swap find sum.key).loop.tick.lhs.decl = none ∧
    selectionRead ``program sumDef 1 1 = some {sumRow with position := 1} ∧
    selectionRead ``program findDef 0 0 = some {findRow with position := 0} ∧
    native ``program sumDef 1 1 sum.loop.tick.lhs.decl = none ∧
    native ``program findDef 0 0 find.loop.tick.lhs.decl = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Evaluate the typed reader with the same owner and position mutations.
    No native syntax path or selected definition is supplied. -/
theorem typedVerdicts :
    typed program ``program sum 0 = some (observed ``program sum sumRow) ∧
    typed program ``program find 1 = some (observed ``program find findRow) ∧
    typed program ``program (swap sum find.key) 0 = none ∧
    typed program ``program (swap find sum.key) 1 = none ∧
    loweringRead ``program sum 1 = some {sumRow with position := 1} ∧
    loweringRead ``program find 0 = some {findRow with position := 0} ∧
    typed program ``program sum 1 = none ∧
    typed program ``program find 0 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Theseus.Tests.Lowering.TickBinding
