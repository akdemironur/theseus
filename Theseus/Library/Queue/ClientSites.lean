import Theseus.Library.Queue.ClientScript

/-! Public automatic-site calculations. The constructor's caller supplies
a live zero-initialized array and a valid scope in either declaration order. -/
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed

abbrev Local := Automatic.Site

structure Distinct (d : Layout) : Prop where
  data : d.data ≠ d.queue
  output : d.data ≠ d.out
  vars : d.queue ≠ d.out

namespace Layout
variable (d : Layout)

def dataSite : Local := ⟨d.data, ({} : Memory).blocks, {}, ({} : Memory).scopes⟩
def values (n : Nat) := d.dataSite.install (Automatic.Site.active n ∅)
def scopeData : Scope :=
  {names := [(d.data,d.dataSite.addr)], owned := [d.dataSite.blocks.size]}

def early (n : Nat) : Local := ⟨d.out,(d.values n).blocks,d.scopeData,[{}]⟩
def createLast (n : Nat) (old : Int) : Fresh :=
  ⟨((d.early n).install ((d.early n).liveInt old)).blocks,d.queue,
    {names := [(d.out,(d.early n).addr),(d.data,d.dataSite.addr)],
     owned := [(d.early n).blocks.size,d.dataSite.blocks.size]},[{}],d.dataSite.addr⟩

def createFirst (n : Nat) : Fresh :=
  ⟨(d.values n).blocks,d.queue,d.scopeData,[{}],d.dataSite.addr⟩

def late (n : Nat) (m : Memory) : Local :=
  ⟨d.out,m.blocks,(d.createFirst n).scheduled,[{}]⟩

def prior (f : Fresh) (n : Nat) : Prop :=
  f.id = d.queue ∧ f.base = d.dataSite.addr ∧ f.bs.size < 4 ∧
    f.bs[d.dataSite.addr.block]? = some (some (Automatic.Site.active n ∅)) ∧
    f.before.constantFloor = none ∧ f.destination.lookup d.data = .ok (.loc d.dataSite.addr)

variable {d : Layout} {n : Nat} {old : Int} {m : Memory}

theorem priorLast (h : Distinct d) : d.prior (d.createLast n old) n := by
  refine ⟨rfl,rfl,by change 3 < 4; decide,rfl,rfl,?_⟩
  simp [Fresh.destination,Fresh.named,createLast,Memory.lookup,List.lookup,
    show (d.data == d.queue) = false by simp [h.data],
    show (d.data == d.out) = false by simp [h.output],Pure.pure,Except.pure]

theorem priorFirst (h : Distinct d) : d.prior (d.createFirst n) n := by
  refine ⟨rfl,rfl,by change 2 < 4; decide,rfl,rfl,?_⟩
  simp [Fresh.destination,Fresh.named,createFirst,scopeData,Memory.lookup,List.lookup,
    show (d.data == d.queue) = false by simp [h.data],Pure.pure,Except.pure]

theorem late_before (built : Constructed (d.createFirst n) m) :
    (d.late n m).before = m := by
  cases m
  have eq := built.scopes
  dsimp at eq
  rw [eq]
  rfl

theorem prior.argument {p : Program} {f : Fresh} {row : Nat}
    (h : d.prior f n) (pos : 0 < n) :
    Eval p (d.dataArg n row) f.destination (.ptr f.base) f.destination := by
  obtain ⟨_,base,_,present,_,lookup⟩ := h
  have bound : d.dataSite.addr.block < f.bs.size := (Array.getElem?_eq_some_iff.mp present).choose
  have nz : d.dataSite.addr.block ≠ 0 := Nat.one_ne_zero
  rw [base]
  refine Eval.cast (Eval.var lookup) (by decide) ?_
  change f.destination.address (.loc d.dataSite.addr) = _
  have active : f.destination.blocks[d.dataSite.addr.block]? =
      some (some (Automatic.Site.active n ∅)) := by
    simp [Fresh.destination,Array.getElem?_push,Nat.ne_of_lt bound,present]
  simp [Memory.address,Memory.element,Memory.storageAt,nz,active,
    show d.dataSite.addr.index = 0 by rfl,Automatic.Site.active,pos,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem prior.range {f : Fresh} (h : d.prior f n) : Range f.before f.base n := by
  obtain ⟨_,base,_,present,rt,_⟩ := h
  rw [base]
  exact ⟨Nat.one_ne_zero,⟨_,present,rfl,rfl,by change 0+n ≤ n; omega⟩,rt⟩

private theorem splitBuilt {f : Fresh} {i : Nat} {b : Block}
    (built : Constructed f m) (hb : m.blocks[i]? = some (some b)) :
    f.site.ownsBlock i ∨ f.bs[i]? = some (some b) := by
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases lt : i < f.bs.size
  · exact Or.inr ((built.prior _ lt).symm.trans hb)
  by_cases hi : f.bs.size + 5 ≤ i
  · simp [built.retired i hi bound] at hb
  · left
    change f.bs.size ≤ i ∧ i ≤ f.bs.size + 4
    omega

private theorem lastCovers (built : Constructed (d.createLast n old) m) :
    Covers (d.createLast n old).site (d.early n).blocks.size m := by
  intro i b hb
  rcases splitBuilt built hb with inside|prior
  · exact .inl inside
  right
  have lt : i < 3 := (Array.getElem?_eq_some_iff.mp prior).choose
  have slots : i = d.dataSite.addr.block ∨ i = (d.early n).blocks.size := by
    by_cases zero : i = 0
    · subst i; cases prior
    · change i = 1 ∨ i = 2
      omega
  refine ⟨slots,?_⟩
  rcases slots with rfl|rfl
  · have eq : some (some (Automatic.Site.active n ∅)) = some (some b) := prior
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  · have eq : some (some ((d.early n).liveInt old)) = some (some b) := prior
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem firstCovers (built : Constructed (d.createFirst n) m) :
    Covers (d.createFirst n).site m.blocks.size ((d.late n m).install ((d.late n m).liveInt old)) := by
  intro i b hb
  by_cases last : i = m.blocks.size
  · subst i
    have eq := (d.late n m).present ((d.late n m).liveInt old)
    cases Option.some.inj (Option.some.inj (hb.symm.trans eq))
    exact .inr ⟨Or.inr rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have prev : m.blocks[i]? = some (some b) := by
    simpa [late,Automatic.Site.install,Array.getElem?_push,last] using hb
  rcases splitBuilt built prev with inside|prior
  · exact .inl inside
  have lt : i < 2 := (Array.getElem?_eq_some_iff.mp prior).choose
  have eq : i = d.dataSite.addr.block := by
    by_cases zero : i = 0
    · subst i; cases prior
    · change i = 1
      omega
  subst i
  have eq : some (some (Automatic.Site.active n ∅)) = some (some b) := prior
  cases Option.some.inj (Option.some.inj eq)
  exact .inr ⟨Or.inl rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem lastContext (built : Constructed (d.createLast n old) m)
    (h : Distinct d) (first : d.outFirst = true) :
    Context d (d.createLast n old).site (d.early n).blocks.size m := by
  let s := (d.createLast n old).site
  let y := d.early n
  have names : m.scopes =
    [{names := [(d.queue,s.loc),(d.out,y.addr),(d.data,d.dataSite.addr)],
      owned := [s.root,y.blocks.size,s.base.block],exits := [("",.loc s.loc)]},{}] := built.scopes
  refine ⟨Or.inl (by change 2 < 3; decide),by change 2 ≠ 1; decide,rfl,?_,?_,?_,lastCovers built⟩
  · simp [Memory.lookup,names,Pure.pure,Except.pure,s]
  · simp [Memory.lookup,names,List.lookup, show (d.out == d.queue) = false by simp [Ne.symm h.vars],
      Pure.pure,Except.pure]
    rfl
  · refine ⟨[(d.queue,s.loc),(d.out,y.addr),(d.data,d.dataSite.addr)],?_⟩
    simp only [order,first,↓reduceIte]
    exact names

theorem firstContext (built : Constructed (d.createFirst n) m)
    (h : Distinct d) (first : d.outFirst = false) :
    Context d (d.createFirst n).site m.blocks.size
      ((d.late n m).install ((d.late n m).liveInt old)) := by
  let s := (d.createFirst n).site
  let y := d.late n m
  have names : (y.install (y.liveInt old)).scopes =
      [{names := [(d.out,y.addr),(d.queue,s.loc),(d.data,d.dataSite.addr)],
        owned := [y.blocks.size,s.root,s.base.block],exits := [("",.loc s.loc)]},{}] := rfl
  have size : m.blocks.size = (d.createFirst n).site.root + 8 := built.size
  refine ⟨Or.inr (by change (d.createFirst n).site.root + 4 < m.blocks.size; omega),
    by rw [size]; change 2+8 ≠ 1; decide,rfl,?_,?_,?_,firstCovers built⟩
  · change (y.install (y.liveInt old)).lookup d.queue = _
    rw [Memory.lookup,names]
    simp [List.lookup,show (d.queue == d.out) = false by simp [h.vars],Pure.pure,Except.pure,s]
  · change (y.install (y.liveInt old)).lookup d.out = _
    rw [Memory.lookup,names]
    simp [Pure.pure,Except.pure]
    rfl
  · refine ⟨[(d.out,y.addr),(d.queue,s.loc),(d.data,d.dataSite.addr)],?_⟩
    simp only [order,first,Bool.false_eq_true,↓reduceIte]
    exact names

end Layout
end Theseus.Library.Queue.Client
