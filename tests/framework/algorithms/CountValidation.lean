import Theseus.Framework.AlgorithmInvocation

/-! Reflect an initial counting range into the iterator and invocation rules.
The addresses, generations and extent come from the caller's typed range.
The checker follows both pointers and reads the actual sparse backing block.
This establishes physical input facts. A logical call still needs its borrow. -/
namespace Theseus.Framework.Algorithm.Count.Validation
open Library Logic Logic.Indexed Logic.Iter

/-- A missing block cannot satisfy any check that uses its contents. -/
def blockAt (m : Memory) (i : Nat) : Block :=
  match m.blocks[i]? with
  | some (some b) => b
  | _ => default

private def present (m : Memory) (i : Nat) : Bool :=
  match m.blocks[i]? with
  | some (some _) => true
  | _ => false

private theorem found {m : Memory} {i : Nat} (ok : present m i = true) :
    m.blocks[i]? = some (some (blockAt m i)) := by
  cases e : m.blocks[i]? with
  | none => simp [present,e] at ok
  | some b =>
    cases b with
    | none => simp [present,e] at ok
    | some b => simp [blockAt,e]

private def pointer? : Value → Option Addr
  | .ptr a => some a
  | _ => none

private def number? : Value → Option Int
  | .num x => some x
  | _ => none

private theorem pointer_eq {v : Value} {a : Addr} (h : pointer? v = some a) : v = .ptr a := by
  cases v <;> simp_all [pointer?]

private theorem number_eq {v : Value} {x : Int} (h : number? v = some x) : v = .num x := by
  cases v <;> simp_all [number?]

def attached (d : Dict) (m : Memory) (s : Cursor) : Bool :=
  match d.mode with
  | .raw => decide (s.loc = s.field)
  | .object =>
    let b := blockAt m s.loc.block
    present m s.loc.block && decide (s.loc.block ≠ 0 ∧ s.loc.index < b.size ∧
      b.ty = some (.record d.cls) ∧ b.phase = .live ∧ b.elements = none ∧
      b.derivedRoot = none ∧ b.arraySite = none ∧ m.constantFloor = none ∧
      (b.fields.find? (·.id == d.field)).bind (·.binding) = some s.field)

theorem attached_sound {d : Dict} {m : Memory} {s : Cursor} (ok : attached d m s = true) :
    Attached d m s := by
  constructor
  · intro mode
    simpa [attached,mode] using ok
  · intro mode
    simp only [attached,mode,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨has,nz,bound,ty,phase,el,root,site,rt,field⟩ := ok
    refine ⟨_,⟨nz,found has,bound,ty,.inl phase,el,root,site,rt⟩,phase,?_⟩
    cases eq : (blockAt m s.loc.block).fields.find? (·.id == d.field) with
    | none => simp [eq] at field
    | some f => exact ⟨f,rfl,by simpa [eq] using field⟩

private def owner (m : Memory) (o : Owner) : Bool :=
  let b := blockAt m o.block
  present m o.block && decide (o.block ≠ 0 ∧ 0 < o.size ∧ b.generation = o.generation ∧
    b.ty = some o.ty ∧ b.size = o.size ∧ b.phase = .live ∧ b.position = none ∧
    b.elements = none ∧ b.scalarPrefix = none ∧ m.constantFloor = none)

private theorem live_of_owner {m : Memory} {o : Owner} (ok : owner m o = true) : Live m o := by
  simp only [owner,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨has,nz,pos,gen,ty,size,phase,root,el,prefixDone,rt⟩ := ok
  exact ⟨nz,pos,⟨_,found has,gen,ty,size,phase,root,el,prefixDone⟩,rt⟩

private def endpoint (d : Dict) (m : Memory) (s : Cursor) (a : Addr) : Bool :=
  let b := blockAt m s.field.block
  present m s.field.block && decide (s.field.block ≠ 0 ∧ s.field.index < b.size ∧
    b.ty = some d.ptr ∧ b.generation = s.generation ∧ Memory.cellPhase b s.field.index = .live ∧
    pointer? (b.cells.getD s.field.index b.fill) = some a ∧ m.constantFloor = none)

private theorem slot_of_endpoint {d : Dict} {m : Memory} {s : Cursor} {a : Addr}
    (ok : endpoint d m s a = true) :
    Slot m s.field (blockAt m s.field.block) s.generation d.ptr .live (.ptr a) := by
  simp only [endpoint,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨has,nz,bound,ty,gen,phase,val,rt⟩ := ok
  exact ⟨nz,found has,bound,ty,gen,phase,pointer_eq val,trivial,rt⟩

private def fitsDec (k : Search.Scalar) (x : Int) : Decidable (k.fits x) := by
  cases k
  · change Decidable (-2147483648 ≤ x ∧ x ≤ 2147483647)
    infer_instance
  · change Decidable (0 ≤ x ∧ x ≤ 4294967295)
    infer_instance

private def contents (k : Search.Scalar) (b : Block) (i : Nat) (xs : List Int) : Bool :=
  xs.zipIdx.all fun z =>
    letI := fitsDec k z.1
    decide (k.fits z.1 ∧ number? (b.cells.getD (i + z.2) b.fill) = some z.1)

private theorem contents_at {k : Search.Scalar} {b : Block} {i : Nat} {xs : List Int}
    (ok : contents k b i xs = true) (j : Nat) (x : Int) (idx : xs[j]? = some x) :
    k.fits x ∧ b.cells.getD (i+j) b.fill = .num x := by
  unfold contents at ok
  have h := List.all_eq_true.mp ok (x,j) (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  letI := fitsDec k x
  have facts : k.fits x ∧ number? (b.cells.getD (i+j) b.fill) = some x := of_decide_eq_true h
  exact ⟨facts.1,number_eq facts.2⟩

variable {d : Dict}

/-- Check the same caller memory for both endpoints and all borrowed values.
A subrange may start above zero or be empty, even at the one-past index. -/
def check (w : Range d) (m : Memory) (xs : List Int) : Bool :=
  (owner m w.owner && (attached d m w.it && attached d m w.stop)) &&
  ((endpoint d m w.it (w.owner.addr w.first) && endpoint d m w.stop (w.owner.addr w.last)) &&
   (decide (w.first + xs.length = w.last ∧ xs.length ≤ 2147483647 ∧
      m.blocks.size + d.slots xs.length ≤ 2^31) &&
    contents d.kind (blockAt m w.owner.block) w.first xs))

theorem sound {w : Range d} {m : Memory} {xs : List Int} (ok : check w m xs = true) :
    Inputs w m xs ∧ Suffix w m w.first xs (blockAt m w.it.field.block) := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨ho,hl,hr⟩,⟨hp,he⟩,⟨len,small,room⟩,values⟩ := ok
  have live := live_of_owner ho
  have left := attached_sound hl
  have right := attached_sound hr
  have ordered : w.first ≤ w.last := by omega
  refine ⟨⟨live,left,right,len,?_,small,room⟩,⟨live.span ordered w.endBound,left,right,
    slot_of_endpoint hp,_,slot_of_endpoint he⟩,len,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
    exact (contents_at values j x hj).1
  · intro j x hj
    obtain ⟨b,hb,gen,ty,size,phase,_,_,complete⟩ := live.storage
    have same : blockAt m w.owner.block = b := by simp [blockAt,hb]
    rw [same] at values
    refine ⟨b,live.nz,hb,?_,ty.trans (congrArg some w.ty),gen,?_,
      (contents_at values j x hj).2,?_,live.runtime⟩
    · change w.first + j < b.size
      have lt := (List.getElem?_eq_some_iff.mp hj).choose
      have bound := w.endBound
      omega
    · simp [Memory.cellPhase,complete,phase]
    · unfold Dict.elem
      cases d.kind <;> trivial

/-! Read both variables in the caller's own scope and recover their pointees.
Each accepted location is tied to a successful lookup. The caller still
specifies the desired content and the selected specialization's key value. -/

private structure Endpoint (m : Memory) (id : String) where
  cursor : Cursor
  target : Addr
  lookup : m.lookup id = .ok (.loc cursor.loc)

private def inspect? (d : Dict) (m : Memory) (id : String) : Option (Endpoint m id) :=
  match eq : m.lookup id with
  | .ok (.loc loc) => do
    let field ← match d.mode with
      | .raw => some loc
      | .object =>
        ((blockAt m loc.block).fields.find? (·.id == d.field)).bind (·.binding)
    let b := blockAt m field.block
    let .ptr target := b.cells.getD field.index b.fill | none
    return ⟨⟨loc,field,b.generation⟩,target,eq⟩
  | _ => none

structure Located (d : Dict) (m : Memory) (first last : String) (key : Int) (xs : List Int) where
  w : Count.Range d
  left : m.lookup first = .ok (.loc w.it.loc)
  right : m.lookup last = .ok (.loc w.stop.loc)
  value : w.key = key
  input : Inputs w m xs
  prepared : Suffix w m w.first xs (blockAt m w.it.field.block)

/-- Validate before returning any evidence. The owner may begin before the
first pointee, and both endpoints may designate one-past the same array. -/
def locate? (d : Dict) (m : Memory) (first last : String) (key : Int) (xs : List Int) :
    Option (Located d m first last key xs) := do
  let l ← inspect? d m first
  let r ← inspect? d m last
  let b := blockAt m l.target.block
  let o : Owner := ⟨l.target.block,b.generation,d.elem,b.size⟩
  letI := fitsDec d.kind key
  if h : r.target.block = o.block ∧ r.target.index ≤ o.size ∧ d.kind.fits key ∧
      l.cursor.field.block ≠ r.cursor.field.block ∧ l.cursor.field.block ≠ o.block then
    let w : Count.Range d := ⟨o,l.target.index,r.target.index,key,l.cursor,r.cursor,rfl,
      h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
    if ok : check w m xs = true then
      let facts := sound ok
      return ⟨w,l.lookup,r.lookup,rfl,facts.1,facts.2⟩
    else none
  else none

def locate (d : Dict) (m : Memory) (first last : String) (key : Int) (xs : List Int)
    (ok : (locate? d m first last key xs).isSome = true) : Located d m first last key xs :=
  (locate? d m first last key xs).get ok

end Theseus.Framework.Algorithm.Count.Validation
