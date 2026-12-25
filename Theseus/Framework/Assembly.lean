import Theseus.Framework.ShiftLink
import Theseus.Framework.AssemblyScope

/-! Assembly of two disjoint headers. The target programs are inputs.
We check equality of their complete ordered bodies after a local id map.
Only the smaller Shift fragment admits a semantic transport theorem. -/
namespace Theseus.Framework.Assembly

abbrev Names := String → String

/-- Suggest names by aligning the declarations of the source with a
    contiguous block of records and functions in the target. The checked
    equations below still test every use and every node against the target. -/
private def window (q p : Program) (r i : Nat) : Program :=
  { funcs := (q.funcs.drop i).take p.funcs.length
    records := (q.records.drop r).take p.records.length }

def align (p q : Program) (r i : Nat) : Names :=
  fun name => (((ids p).zip (ids (window q p r i))).lookup name).getD name

variable (ρ : Names)

def param (x : Param) : Param := {x with id := ρ x.id}

mutual
def renameExpr : Expr → Expr
  | .var i id => .var i (ρ id)
  | .cast i c x => .cast i c (renameExpr x)
  | .unary i op post x => .unary i op post (renameExpr x)
  | .binary i op a b => .binary i op (renameExpr a) (renameExpr b)
  | .member i base id => .member i (renameExpr base) (ρ id)
  | .deleteObj i arr e => .deleteObj i arr (renameExpr e)
  | .call i key args => .call i key (renameArgs args)
  | .specialization i key args => .specialization i key (renameArgs args)
  | .construct i key args => .construct i key (renameArgs args)
  | .aggregate i form args => .aggregate i form (renameArgs args)
  | .initList i args => .initList i (renameArgs args)
  | e => e
def renameArgs : List Expr → List Expr
  | [] => []
  | x :: xs => renameExpr x :: renameArgs xs
end

mutual
private def renameStmt : Stmt → Stmt
  | .seq ss => .seq (renameStmts ss)
  | .block ss => .block (renameStmts ss)
  | .decl x e => .decl (param ρ x) (renameExpr ρ e)
  | .arrayDecl x e => .arrayDecl (param ρ x) (renameExpr ρ e)
  | .fieldInit x e => .fieldInit (param ρ x) (renameExpr ρ e)
  | .eval e => .eval (renameExpr ρ e)
  | .ret e => .ret (e.map (renameExpr ρ))
  | .branch c s t => .branch (renameExpr ρ c) (renameStmt s) (renameStmt t)
  | .loop c body inc first => .loop (renameExpr ρ c) (renameStmt body) (renameStmt inc) first
  | s => s
private def renameStmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => renameStmt s :: renameStmts ss
end

def functionRow (f : Func) : Func :=
  {f with params := f.params.map (param ρ), body := renameStmt ρ f.body}

def recordRow (r : Record) : Record := {r with fields := r.fields.map (param ρ)}

/-- Absolute slots, ordered lookup and the no-competition requirement
    refer to the entire target table, including the other package. -/
structure Part {α : Type} (label : α → String) (f : α → α)
    (xs table : List α) (start : Nat) : Prop where
  atSlot : ∀ {i x}, xs[i]? = some x → table[start+i]? = some (f x)
  reads : ∀ key ∈ xs.map label, table.filter (label · == key) = (xs.filter (label · == key)).map f

section Tables
variable {α : Type} {label : α → String} {f g : α → α} {xs ys table : List α}

private theorem avoid {key : String} (absent : key ∉ ys.map label)
    (fixed : ∀ y, label (g y) = label y) :
    (ys.map g).filter (label · == key) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z mem
  obtain ⟨hz,test⟩ := List.mem_filter.mp mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact absent (List.mem_map.mpr ⟨y,hy,(fixed y).symm.trans (eq_of_beq test)⟩)

private theorem split (left : ∀ x, label (f x) = label x) (right : ∀ y, label (g y) = label y)
    (rows : table = xs.map f ++ ys.map g)
    (unique : (xs.map label ++ ys.map label).Nodup) :
    Part label f xs table 0 ∧ Part label g ys table xs.length := by
  subst table
  have sep := (List.nodup_append.mp unique).2.2
  constructor
  · constructor
    · intro i x h
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [Nat.zero_add,List.getElem?_append_left (by simpa using lt),List.getElem?_map,h]
      rfl
    · intro key mem
      have no : key ∉ ys.map label := fun h => sep _ mem _ h rfl
      rw [List.filter_append,avoid no right,List.append_nil,List.filter_map]
      simp only [Function.comp_def,left]
  · constructor
    · intro i y h
      rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
        List.getElem?_map,h]
      rfl
    · intro key mem
      have no : key ∉ xs.map label := fun h => sep _ h _ mem rfl
      rw [List.filter_append,avoid no left,List.nil_append,List.filter_map]
      simp only [Function.comp_def,right]

private theorem injectOn {β : Type} {u : α → β} {x y : α} (unique : (xs.map u).Nodup)
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : u x = u y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp hx with rfl|inLeft <;> rcases List.mem_cons.mp hy with rfl|inRight
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,inRight,eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,inLeft,eq⟩))
    · exact ih unique.2 inLeft inRight
end Tables

open Transport

structure Embeds (ρ : Names) (src dst : Program) (r i : Nat) : Prop where
  records : Part Record.name (recordRow ρ) src.records dst.records r
  funcs : Part Func.name (functionRow ρ) src.funcs dst.funcs i
  constants : src.constantFns = [] ∧ dst.constantFns = []

/-- Derive the one-field method premises from a package embedding.
    Only source selection and the local compatibility equations are supplied.
    Both destination lookups and both destination positions are consequences. -/
theorem Embeds.method {ρ : Names} {p q : Program} {r i : Nat} (mapped : Embeds ρ p q r i)
    {s : Shift} {d : Method} {j l : Nat}
    (source : Binding.Holds p d.call) (one : d.call.functions = [d.fn s.action d.body])
    (named : d.layout.name = s.owner)
    (original : p.records.filter (·.name == s.owner) = [d.layout])
    (fnPos : p.funcs[j]? = some (d.fn s.action d.body))
    (recPos : p.records[l]? = some d.layout)
    (fn : functionRow ρ (d.fn s.action d.body) = d.fn s.action d.mapped)
    (record : recordRow ρ d.layout = s.action.layout d.layout)
    (body : s.action.instruction (.exec d.body) = .exec d.mapped)
    (only : ∃ t, d.layout.fields = [⟨s.old,t,false⟩])
    (plain : d.layout.virtuals = [] ∧ d.layout.virtualDtor = false ∧ d.layout.aggregateTails = [])
    (allowed : s.supports d.body = true) :
    s.Checked p q d l j (r+l) (i+j) := by
  have key : d.call.key ∈ p.funcs.map Func.name :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? fnPos,rfl⟩
  have owner : s.owner ∈ p.records.map Record.name :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? recPos,named⟩
  have target : Binding.Holds q {d.call with functions := [d.fn s.action d.mapped]} := by
    constructor
    · exact (mapped.funcs.reads _ key).trans (by rw [source.rows,one,List.map_singleton,fn])
    · exact Eq.trans (congrArg (·.contains d.call.key) (mapped.constants.2.trans mapped.constants.1.symm))
        source.constant
  have shifted := mapped.records.reads _ owner
  rw [original,List.map_singleton,record] at shifted
  exact ⟨⟨source,one,target,original,shifted,body,rfl,rfl⟩,
    fnPos,(mapped.funcs.atSlot fnPos).trans (congrArg some fn),
    recPos,(mapped.records.atSlot recPos).trans (congrArg some record),only,plain,allowed⟩

/-- Ordered, nonoverlapping declaration blocks. Constants and modules
    require their own linking rules and are excluded here. -/
structure Joined (l r : Names) (a b q : Program) : Prop where
  methods : q.funcs = a.funcs.map (functionRow l) ++ b.funcs.map (functionRow r)
  types : q.records = a.records.map (recordRow l) ++ b.records.map (recordRow r)
  names : (a.funcs.map Func.name ++ b.funcs.map Func.name).Nodup
  layouts : (a.records.map Record.name ++ b.records.map Record.name).Nodup
  sourceLeft : eligible a = true
  sourceRight : eligible b = true
  target : eligible q = true
  distinct : ((ids a).map l ++ (ids b).map r).Nodup
  receiver : l "this" = "this" ∧ r "this" = "this" ∧
    "this" ∉ (ids a).map l ++ (ids b).map r
  constants : a.constantFns = [] ∧ b.constantFns = [] ∧ q.constantFns = []

variable {l r : Names} {a b q : Program}

theorem Joined.embeddings (h : Joined l r a b q) :
    Embeds l a q 0 0 ∧ Embeds r b q a.records.length a.funcs.length := by
  have f := split (label := Func.name) (f := functionRow l) (g := functionRow r) (fun _ => rfl) (fun _ => rfl) h.methods h.names
  have t := split (label := Record.name) (f := recordRow l) (g := recordRow r) (fun _ => rfl) (fun _ => rfl) h.types h.layouts
  exact ⟨⟨t.1,f.1,h.constants.1,h.constants.2.2⟩,⟨t.2,f.2,h.constants.2⟩⟩

theorem Joined.absent (h : Joined l r a b q) {key : String}
    (ha : key ∉ a.funcs.map Func.name) (hb : key ∉ b.funcs.map Func.name) :
    (Binding.read q key).functions = [] ∧ (Binding.read q key).constant = false := by
  simp only [Binding.read,h.methods,List.filter_append,
    avoid ha (g := functionRow l) (fun _ => rfl),
    avoid hb (g := functionRow r) (fun _ => rfl),h.constants.2.2]
  exact ⟨rfl,rfl⟩

theorem Joined.separate (h : Joined l r a b q) {x y : Func} (hx : x ∈ a.funcs)
    (hy : y ∈ b.funcs) : (functionRow l x).name ≠ (functionRow r y).name :=
  (List.nodup_append.mp h.names).2.2 x.name (List.mem_map_of_mem hx) y.name (List.mem_map_of_mem hy)

/-- Number the two kinds of source slot before joining them. -/
def slot {n m : Nat} : Fin n ⊕ Fin m → Nat
  | .inl i => i.val
  | .inr i => n + i.val

theorem slot_injective {n m : Nat} : Function.Injective (slot (n := n) (m := m)) := by
  intro x y eq
  cases x <;> cases y <;> simp only [slot] at eq <;> first | omega | (congr 1; omega)

/-- The same source id can occur in both headers. Qualify it by its
    issuing package before mapping it. Receiver identity uses the function
    slot instead and is excluded from this local declaration inventory. -/
abbrev Local (a : Program) := {x : String // x ∈ ids a}

def relocate (l r : Names) : Local a ⊕ Local b → String
  | .inl x => l x.val
  | .inr y => r y.val

theorem Joined.injective (h : Joined l r a b q) :
    Function.Injective (relocate (a := a) (b := b) l r) := by
  obtain ⟨hl,hr,sep⟩ := List.nodup_append.mp h.distinct
  intro u v eq
  cases u with
  | inl x =>
    cases v with
    | inl y => exact congrArg Sum.inl (Subtype.ext (injectOn hl x.property y.property eq))
    | inr y => exact (sep (l x) (List.mem_map_of_mem x.property)
        (r y) (List.mem_map_of_mem y.property) eq).elim
  | inr x =>
    cases v with
    | inl y => exact (sep (l y) (List.mem_map_of_mem y.property)
        (r x) (List.mem_map_of_mem x.property) eq.symm).elim
    | inr y => exact congrArg Sum.inr (Subtype.ext (injectOn hr x.property y.property eq))

/-- A checked inverse test on the finite image. Declaration order differs
    from id order when all record fields precede all function bodies. -/
def covers (l r : Names) (a b q : Program) : Bool :=
  let image := (ids a).map l ++ (ids b).map r
  (ids q).all image.contains && image.all (ids q).contains

theorem coverage (ok : covers l r a b q = true) (x : String) :
    x ∈ ids q ↔ ∃ u : Local a ⊕ Local b, relocate l r u = x := by
  obtain ⟨full,valid⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro hx
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp full x hx)
    rcases List.mem_append.mp mem with ha|hb
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp ha
      exact ⟨.inl ⟨y,hy⟩,eq⟩
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp hb
      exact ⟨.inr ⟨y,hy⟩,eq⟩
  · rintro ⟨u,rfl⟩
    apply List.contains_iff_mem.mp
    apply List.all_eq_true.mp valid
    cases u with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem x.property)
    | inr x => exact List.mem_append_right _ (List.mem_map_of_mem x.property)

end Theseus.Framework.Assembly
