import Theseus.Logic.Slice

/-! A caller-owned prefix and an append-only stack of scalar locals.
    The physical store contains all locals, including tombstones. Only
    the caller's prefix belongs in the indexed authority during the call.
    Every data write changes both stores at the same address. -/

namespace Theseus.Framework.Buffer
open Logic Logic.Indexed

structure Binding where
  id : String
  pos : Nat
  ty : Ty
  val : Option Value
  parameter : Bool := false

abbrev Env := List (List Binding)

def Binding.addr (d : Binding) (m : Memory) : Addr := ⟨m.blocks.size + d.pos,0⟩

def Binding.block (d : Binding) : Block :=
  { storage := .auto, size := 1, ty := some d.ty, fill := .uninit
    phase := if d.val.isSome then .live else .reserved
    localDecl := if d.parameter then none else some d.id
    cells := match d.val with | none => ∅ | some x => (∅ : Std.TreeMap Nat Value).insert 0 x }

def scope (m : Memory) (ds : List Binding) : Scope :=
  { names := ds.map fun d => (d.id,d.addr m)
    owned := ds.map fun d => (d.addr m).block }

structure Footprint (m out : Memory) (a : Addr) (used : Nat) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + used
  other : ∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  buffer : ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, out.blocks[a.block]? = some (some {b with cells})

/-- Every private slot is either accounted for by a unique binding or dead. -/
structure Private (m cur : Memory) (n : Nat) (env : Env) : Prop where
  size : cur.blocks.size = m.blocks.size + n
  scopes : cur.scopes = env.map (scope m) ++ m.scopes
  apart : env.flatten.Pairwise fun d e => d.pos ≠ e.pos
  live : ∀ d ∈ env.flatten, cur.blocks[(d.addr m).block]? = some (some d.block)
  cover : ∀ j, m.blocks.size ≤ j → j < cur.blocks.size →
    cur.blocks[j]? = some none ∨ ∃ d ∈ env.flatten, (d.addr m).block = j

structure Frame (m store cur : Memory) (a : Addr) (n : Nat) (env : Env) : Prop extends
    Private m cur n env where
  within : a.block < m.blocks.size
  runtime : m.constantFloor = none
  storeRuntime : store.constantFloor = none
  limit : store.blocks.size = m.blocks.size
  same : ∀ j, j < m.blocks.size → store.blocks[j]? = cur.blocks[j]?
  other : ∀ j, j < m.blocks.size → j ≠ a.block → cur.blocks[j]? = m.blocks[j]?
  buffer : ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, cur.blocks[a.block]? = some (some {b with cells})

variable {m cur store out : Memory} {a : Addr} {n len : Nat} {env : Env}
  {ds : List Binding} {d e : Binding} {b : Block} {v : Value} {j : Nat}

theorem Frame.empty (runtime : m.constantFloor = none) (within : a.block < m.blocks.size) :
    Frame m m m a 0 [] :=
  ⟨⟨rfl,rfl,.nil,by simp,by intros; omega⟩,within,runtime,runtime,rfl,
    fun _ _ => rfl,fun _ _ _ => rfl,fun b hb => ⟨b.cells,hb⟩⟩

theorem Frame.start (r : Range m a len) : Frame m m m a 0 [] :=
  Frame.empty r.runtime (Array.getElem?_eq_some_iff.mp r.allocated.choose_spec.1).choose

theorem Frame.enter (f : Frame m store cur a n env) :
    Frame m store cur.enter a n ([]::env) := by
  refine { f with toPrivate := ⟨f.size,?_,f.apart,f.live,f.cover⟩ }
  simp [Memory.enter,f.scopes,scope]

theorem Frame.runtimeNow (f : Frame m store cur a n env) : cur.constantFloor = none := by
  simp [Memory.constantFloor,f.scopes,List.findSome?_append,
    List.findSome?_eq_none_iff.mpr (show ∀ s ∈ env.map (scope m), s.constantStart = none from by
      simp [scope]),show m.scopes.findSome? (·.constantStart) = none from f.runtime]

theorem Frame.range (f : Frame m store cur a n env) (r : Range m a len) : Range cur a len := by
  obtain ⟨b,hb,ty,el,sz⟩ := r.allocated
  obtain ⟨_,hc⟩ := f.buffer b hb
  exact ⟨r.nz,⟨_,hc,ty,el,sz⟩,f.runtimeNow⟩

theorem Frame.visible (f : Frame m store cur a n []) : Footprint m cur a n := by
  refine ⟨f.scopes,f.size,f.other,?_,f.buffer⟩
  intro j lo hi
  simpa using f.cover j lo hi

theorem Private.bound (h : Private m cur n env) (member : d ∈ env.flatten) :
    d.pos < n := by
  have := (Array.getElem?_eq_some_iff.mp (h.live d member)).choose
  simpa [h.size,Binding.addr] using this

theorem Private.unique (h : Private m cur n env) (hd : d ∈ env.flatten) (he : e ∈ env.flatten)
    (same : d.pos = e.pos) : d = e := by
  have H : ∀ (l : List Binding), l.Pairwise (fun x y => x.pos ≠ y.pos) →
      d ∈ l → e ∈ l → d = e := by
    intro l ok
    induction ok with
    | nil => simp
    | @cons x xs distinct _ ih =>
      simp only [List.mem_cons]
      rintro (rfl | d') (rfl | e')
      · rfl
      · exact False.elim (distinct _ e' same)
      · exact False.elim (distinct _ d' same.symm)
      · exact ih d' e'
  exact H _ h.apart hd he

def grow (m cur : Memory) (env : Env) (d : Binding) : Memory :=
  ⟨cur.blocks.push (some d.block),env.map (scope m) ++ m.scopes⟩

theorem Frame.allocate (f : Frame m store cur a n (ds::env)) (fresh : d.pos = n) :
    Frame m store (grow m cur ((d::ds)::env) d) a (n+1) ((d::ds)::env) := by
  have old : ∀ j, j < cur.blocks.size →
      (cur.blocks.push (some d.block))[j]? = cur.blocks[j]? := by
    intro j lt
    simp only [Array.getElem?_push, Nat.ne_of_lt lt,↓reduceIte]
  have size := f.size
  have addr : (d.addr m).block = cur.blocks.size := by simp [Binding.addr,size,fresh]
  refine ⟨⟨by simp [grow,size,Nat.add_assoc],rfl,?_,?_,?_⟩,
    f.within,f.runtime,f.storeRuntime,f.limit,?_,?_,?_⟩
  · exact .cons (fun e he => by have := f.bound (d := e) he; omega) f.apart
  · intro e mem
    change e ∈ d :: (ds::env).flatten at mem
    rcases List.mem_cons.mp mem with rfl | hm
    · simp [grow,addr]
    · exact (old _ (Array.getElem?_eq_some_iff.mp (f.live _ hm)).choose).trans (f.live _ hm)
  · intro j lo hi
    change j < (cur.blocks.push (some d.block)).size at hi
    rw [Array.size_push] at hi
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | lt
    · exact Or.inr ⟨d,List.mem_cons_self,addr⟩
    · rcases f.cover j lo lt with gap | ⟨e,he,atJ⟩
      · exact Or.inl ((old _ lt).trans gap)
      · exact Or.inr ⟨e,List.mem_cons_of_mem _ he,atJ⟩
  · intro j lt; exact (f.same j lt).trans (old j (by omega)).symm
  · intro j lt ne; exact (old j (by omega)).trans (f.other j lt ne)
  · intro b hb
    obtain ⟨cells,hc⟩ := f.buffer b hb
    exact ⟨cells,(old _ (Array.getElem?_eq_some_iff.mp hc).choose).trans hc⟩

private def release (cur : Memory) (i : Nat) :=
  match cur.blocks[i]? with
  | some (some { storage := .member, .. }) => cur
  | _ => cur.expire i

private theorem release_binding (h : cur.blocks[(d.addr m).block]? = some (some d.block)) :
    release cur (d.addr m).block =
      {cur with blocks := cur.blocks.setIfInBounds (d.addr m).block none} := by
  have lt := (Array.getElem?_eq_some_iff.mp h).choose
  have eq : Memory.retire cur.blocks.size cur.blocks (d.addr m).block =
      cur.blocks.setIfInBounds (d.addr m).block none := by
    cases sz : cur.blocks.size with
    | zero => omega
    | succ n => rw [Memory.retire,h]; rfl
  simp only [release,h,Binding.block,Memory.expire,eq]

/-- Removing one automatic variable before folding the rest of its scope. -/
private def remove (m cur : Memory) (ds : List Binding) (env : Env) (d : Binding) : Memory :=
  ⟨cur.blocks.setIfInBounds (d.addr m).block none,
    scope m ds :: env.map (scope m) ++ m.scopes⟩

private theorem Frame.removeHead (f : Frame m store cur a n ((d::ds)::env)) :
    Frame m store (remove m cur ds env d) a n (ds::env) ∧
    (remove m cur ds env d).leave = cur.leave := by
  have ok : d ∈ ((d::ds)::env).flatten := List.mem_cons_self
  have live := f.live d ok
  have bound := (Array.getElem?_eq_some_iff.mp live).choose
  have old (j : Nat) (lt : j < m.blocks.size) :
      (remove m cur ds env d).blocks[j]? = cur.blocks[j]? :=
    Array.getElem?_setIfInBounds_ne (by simp [Binding.addr]; omega)
  constructor
  · have pair : ∀ e ∈ (ds::env).flatten, d.pos ≠ e.pos :=
      (List.pairwise_cons.mp f.apart).1
    refine ⟨⟨by simp [remove,f.size],rfl,(List.pairwise_cons.mp f.apart).2,?_,?_⟩,
      f.within,f.runtime,f.storeRuntime,f.limit,fun j lt => (f.same j lt).trans (old j lt).symm,
      fun j lt ne => (old j lt).trans (f.other j lt ne),?_⟩
    · intro e he
      have ne := pair e he
      exact (Array.getElem?_setIfInBounds_ne (by simp [Binding.addr,ne] :
        (d.addr m).block ≠ (e.addr m).block)).trans (f.live e (List.mem_cons_of_mem _ he))
    · intro j lo hi
      by_cases eq : (d.addr m).block = j
      · subst j
        exact Or.inl (by simp [remove,bound])
      · simp only [remove,Array.size_setIfInBounds] at hi
        rcases f.cover j lo hi with dead | ⟨e,he,eq'⟩
        · exact Or.inl ((Array.getElem?_setIfInBounds_ne eq).trans dead)
        · rcases List.mem_cons.mp he with rfl | h
          · contradiction
          · exact Or.inr ⟨e,h,eq'⟩
    · intro b hb
      obtain ⟨xs,entry⟩ := f.buffer b hb
      exact ⟨xs,(old _ f.within).trans entry⟩
  · let start := {cur with scopes := env.map (scope m) ++ m.scopes}
    have first := release_binding (cur := start) (m := m) (d := d) live
    simp only [Memory.leave,f.scopes,List.map_cons,List.cons_append,scope,List.foldl_cons,remove]
    change List.foldl release _ _ = List.foldl release (release start _) _
    rw [first]

theorem Frame.leave (f : Frame m store cur a n (ds::env)) : Frame m store cur.leave a n env := by
  induction ds generalizing cur with
  | nil =>
    have eq : cur.leave = {cur with scopes := env.map (scope m) ++ m.scopes} := by
      simp [Memory.leave, f.scopes,scope]
    rw [eq]
    exact {f with toPrivate := ⟨f.size,rfl,f.apart,f.live,f.cover⟩}
  | cons d ds ih =>
    rw [← f.removeHead.2]
    exact ih f.removeHead.1

theorem Frame.noDtor (f : Frame m store cur a n (ds::env)) : cur.actions = [] := by
  have empty (l : List Nat) : Memory.interleaveExits l [] = [] := by cases l <;> rfl
  simp [Memory.actions,f.scopes,scope,empty]

def Binding.save (pos : Nat) (v : Value) (d : Binding) :=
  {d with val := if d.pos = pos then some v else d.val}

def assign (env : Env) (pos : Nat) (v : Value) : Env := env.map (List.map (Binding.save pos v))

def storeLocal (m cur : Memory) (d : Binding) (v : Value) : Memory :=
  {cur with blocks := cur.blocks.setIfInBounds (d.addr m).block (some {d with val := some v}.block)}

theorem Frame.save (f : Frame m store cur a n env) (member : d ∈ env.flatten) (v : Value) :
    Frame m store (storeLocal m cur d v) a n (assign env d.pos v) := by
  have old (j : Nat) (lt : j < m.blocks.size) :
      (storeLocal m cur d v).blocks[j]? = cur.blocks[j]? :=
    Array.getElem?_setIfInBounds_ne (by simp [Binding.addr]; omega)
  have mapped : (assign env d.pos v).flatten = env.flatten.map (Binding.save d.pos v) :=
    (List.map_flatten ..).symm
  have bound := (Array.getElem?_eq_some_iff.mp (f.live _ member)).choose
  refine ⟨⟨by simp [storeLocal,f.size],?_,?_,?_,?_⟩,f.within,f.runtime,f.storeRuntime,f.limit,
    fun j lt => (f.same j lt).trans (old j lt).symm,
    fun j lt ne => (old j lt).trans (f.other j lt ne),?_⟩
  · have same : scope m ∘ List.map (Binding.save d.pos v) = scope m := by
      funext l; simp [scope,List.map_map,Function.comp_def,Binding.addr,Binding.save]
    simp [storeLocal,assign,f.scopes,List.map_map,same]
  · rw [mapped,List.pairwise_map]
    exact f.apart
  · intro e h
    rw [mapped] at h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    by_cases eq : d.pos = w.pos
    · cases f.unique member hw eq
      simp only [Binding.addr] at bound
      simp [storeLocal,Binding.save,Binding.addr,bound]
    · exact (Array.getElem?_setIfInBounds_ne (by simp [Binding.addr,eq] :
        (d.addr m).block ≠ (w.addr m).block)).trans (by
          simpa [Binding.save, Ne.symm eq] using f.live w hw)
  · intro j lo hi
    simp only [storeLocal,Array.size_setIfInBounds] at hi
    rw [mapped]
    by_cases eq : (d.addr m).block = j
    · exact .inr ⟨_,List.mem_map_of_mem member,eq⟩
    rcases f.cover j lo hi with dead | ⟨e,he,atJ⟩
    · exact .inl ((Array.getElem?_setIfInBounds_ne eq).trans dead)
    · exact .inr ⟨_,List.mem_map_of_mem he,atJ⟩
  · intro b hb
    obtain ⟨xs,entry⟩ := f.buffer b hb
    exact ⟨xs,(old _ f.within).trans entry⟩

theorem Frame.write (f : Frame m store cur a n env)
    (present : cur.blocks[a.block]? = some (some b)) (j : Nat) (x : Int) :
    Frame m (put store (advance a j) b (.num x)) (put cur (advance a j) b (.num x)) a n env := by
  have lt := f.within
  refine ⟨⟨by simp [put,f.size],f.scopes,f.apart,?_,?_⟩,f.within,f.runtime,f.storeRuntime,
    by simp [put,f.limit],?_,?_,?_⟩
  · intro d hd
    exact (Array.getElem?_setIfInBounds_ne (by simp [advance,Binding.addr]; omega)).trans (f.live _ hd)
  · intro k lo hi
    simp only [put,Array.size_setIfInBounds] at hi
    simpa only [put,advance,Array.getElem?_setIfInBounds_ne (show a.block ≠ k by omega)] using
      f.cover k lo hi
  · intro k hk
    simp only [put,Array.getElem?_setIfInBounds,f.same k hk,advance,f.limit,f.size]
    simp [lt,show a.block < m.blocks.size+n by omega]
  · intro k hk ne
    exact (Array.getElem?_setIfInBounds_ne (Ne.symm ne)).trans (f.other k hk ne)
  · intro c hc
    obtain ⟨_,old⟩ := f.buffer c hc
    cases Option.some.inj (Option.some.inj (old.symm.trans present))
    simp [put,advance,f.size,show a.block < m.blocks.size+n by omega]

def resolve (env : Env) (id : String) := env.flatten.find? (fun d => id == d.id)

private theorem names (m : Memory) (id : String) (ds : List Binding) :
    (scope m ds).names.lookup id = (ds.find? (fun d => id == d.id)).map (·.addr m) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change List.lookup id ((d.id,d.addr m)::(scope m ds).names) = _
    rw [List.lookup_cons,List.find?_cons,ih]
    cases id == d.id <;> rfl

private theorem localNames (m : Memory) (id : String) (env : Env) :
    (env.map (scope m)).findSome? (fun s => s.names.lookup id) =
      (resolve env id).map (·.addr m) := by
  induction env with
  | nil => rfl
  | cons ds env ih =>
    simp only [List.map_cons,List.findSome?_cons,names,ih]
    simp only [resolve,List.flatten_cons,List.find?_append]
    cases ds.find? (fun d => id == d.id) <;> rfl

variable {id : String}

theorem Frame.lookup (f : Frame m store cur a n env)
    (hit : resolve env id = some d) : cur.lookup id = .ok (.loc (d.addr m)) := by
  simp [Memory.lookup,f.scopes,List.findSome?_append,localNames,hit]
  rfl

theorem Frame.slot (f : Frame m store cur a n env) (hit : resolve env id = some d)
    (has : d.val = some v) (typed : Shape d.ty v) :
    Slot cur (d.addr m) d.block 0 d.ty .live v := by
  have := f.within
  refine ⟨by simp only [Binding.addr]; omega,f.live d (List.mem_of_find?_eq_some hit),
    Nat.zero_lt_one,rfl,rfl,?_,?_,typed,f.runtimeNow⟩
  · simp [Binding.block,Memory.cellPhase,has]
  · simp [Binding.addr,Binding.block,has]

theorem Frame.scalarWrite (f : Frame m store cur a n env) (hit : resolve env id = some d)
    (has : d.val = some v) (typed : Shape d.ty v) (y : Value) :
    cur.write (.loc (d.addr m)) y = .ok (storeLocal m cur d y) := by
  rw [(f.slot hit has typed).write y]
  simp only [storeLocal,put,Binding.block,has,Binding.addr]
  rfl

def declare (m cur : Memory) (ds : List Binding) (env : Env)
    (id : String) (n : Nat) (x : Option Value) : Memory :=
  let d : Binding := ⟨id,n,.int,x,false⟩
  grow m cur ((d::ds)::env) d

theorem Frame.reserve (f : Frame m store cur a n (ds::env))
    (room : m.blocks.size + n < 2^31) (id : String) :
    cur.reserveLocal ⟨id,.int,false⟩ = .ok (declare m cur ds env id n none,⟨m.blocks.size+n,0⟩) := by
  have bound : ¬ m.blocks.size + n ≥ 2^31 := Nat.not_le.mpr room
  simp [Memory.reserveLocal, Memory.reserve, f.size, bound, Bind.bind, Except.bind, Pure.pure,
        Except.pure,f.scopes]
  rfl

theorem Frame.init (f : Frame m store cur a n (ds::env)) (id : String) (x : Int) :
    (declare m cur ds env id n none).initScalar ⟨m.blocks.size+n,0⟩ (.num x) =
      .ok (declare m cur ds env id n (some (.num x))) := by
  have nz : cur.blocks.size ≠ 0 := by have := f.within; rw [f.size]; omega
  have eq : m.blocks.size + n = cur.blocks.size := f.size.symm
  simp [declare,grow,Memory.initScalar,Memory.element,Memory.storageAt,Binding.block,eq,nz,
        Bind.bind, Except.bind, Pure.pure, Except.pure,Array.setIfInBounds,Array.set_push]
  rfl

theorem Frame.declare (f : Frame m store cur a n (ds::env)) (id : String) (x : Option Value) :
    Frame m store (declare m cur ds env id n x) a (n+1) ((⟨id,n,.int,x,false⟩::ds)::env) :=
  f.allocate rfl

end Theseus.Framework.Buffer
