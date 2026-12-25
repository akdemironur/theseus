import Theseus.Library.Queue.Representation

/-! A one-turn FIFO borrow. The first interval starts at the head and
the second restarts at the base. Storage authority for the backing block
is a separate caller resource. A queue retains even its unused cells. -/
noncomputable section
namespace Theseus.Framework.Wrapped
open Logic Logic.Indexed Library Library.Circular Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {a : Addr} {g n head i j : Nat} {xs ys : List Int}
  {q : Buffer Int} {m : Memory} {b : Block} {x : Int}

def walk (γ : GName) (a : Addr) (g n head : Nat) (xs : List Int) := iprop(
  slice γ (advance a head) g (xs.take (n-head)) ∗ slice γ a g (xs.drop (n-head)))

theorem empty : walk γ a g n head [] ⊣⊢ emp := by
  simp only [walk,List.take_nil,List.drop_nil,slice.empty]
  constructor
  · iintro ⟨H,-⟩; iexact H
  · iintro _; iframe

/-- Both intervals are within the same range. When the first reaches
the end, the second cannot cross the head, even in a full ring. -/
theorem bounds (start : head < n) (fit : xs.length ≤ n) (live : Range m a n) :
    Range m (advance a head) (xs.take (n-head)).length ∧
    Range m a (xs.drop (n-head)).length ∧ (xs.drop (n-head)).length ≤ head := by
  refine ⟨live.sub (by simp only [List.length_take]; omega),?_,by simp only [List.length_drop]; omega⟩
  exact live.sub (i := 0) (by simp only [List.length_drop]; omega)

theorem distinct (start : head < n) (fit : xs.length ≤ n) (hi : i < xs.length)
    (hj : j < xs.length) (ne : i ≠ j) :
    advance a (slot n head i) ≠ advance a (slot n head j) := by
  intro same
  have eq : a.index + slot n head i = a.index + slot n head j := congrArg Addr.index same
  exact ne (slot_injective start (by omega) (by omega) (Nat.add_left_cancel eq))

private theorem before (lt : i < n-head) : slot n head i = head+i :=
  Nat.mod_eq_of_lt (by omega : head+i < n)

private theorem after (start : head < n) (bound : i ≤ n) (cross : n-head ≤ i) :
    slot n head i = i - (n-head) := by
  rw [slot,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- Split at any logical position, including exactly at the wrap point.
The reverse entailment reassembles the original borrow. -/
theorem split (start : head < n) (fit : xs.length + ys.length ≤ n) :
    walk γ a g n head (xs ++ ys) ⊣⊢
      walk γ a g n head xs ∗ walk γ a g n (slot n head xs.length) ys := by
  by_cases lt : xs.length < n-head
  · have le := Nat.le_of_lt lt
    simp only [walk,before lt,List.take_append,List.drop_append,
      List.take_of_length_le le,List.drop_eq_nil_of_le le,List.nil_append,
      show n-(head+xs.length) = n-head-xs.length by omega,slice.empty]
    have openHi := slice.split (γ := γ) (a := advance a head) (g := g)
      xs (ys.take (n-head-xs.length))
    have closeHi := slice.join (γ := γ) (a := advance a head) (g := g)
      xs (ys.take (n-head-xs.length))
    rw [advance_add] at openHi closeHi
    constructor
    · iintro ⟨H,L⟩
      ihave ⟨A,B⟩ := openHi $$ H
      iframe
    · iintro ⟨⟨A,-⟩,B,L⟩
      iframe L
      iapply closeHi $$ [$A $B]
  · have le := Nat.le_of_not_lt lt
    have room : ys.length ≤ n-(xs.length-(n-head)) := by omega
    simp only [walk,after start (show xs.length ≤ n by omega) le,
      List.take_append_of_le_length le,List.drop_append_of_le_length le,
      List.take_of_length_le room,List.drop_eq_nil_of_le room,slice.empty]
    have openLo := slice.split (γ := γ) (a := a) (g := g) (xs.drop (n-head)) ys
    have closeLo := slice.join (γ := γ) (a := a) (g := g) (xs.drop (n-head)) ys
    rw [List.length_drop] at openLo closeLo
    constructor
    · iintro ⟨H,L⟩
      ihave ⟨A,B⟩ := openLo $$ L
      iframe
    · iintro ⟨⟨H,A⟩,B,-⟩
      iframe H
      iapply closeLo $$ [$A $B]

/-- A loan exposes a single live integer. Reassembly consumes the new
cell at the same address and generation. -/
theorem focus (start : head < n) (fit : xs.length ≤ n) (pos : xs[i]? = some x) :
    walk γ a g n head xs ⊢ integer γ (advance a (slot n head i)) g x ∗
      ∀ y : Int, integer γ (advance a (slot n head i)) g y -∗ walk γ a g n head (xs.set i y) := by
  by_cases lt : i < n-head
  · have hit : (xs.take (n-head))[i]? = some x := (List.getElem?_take_of_lt lt).trans pos
    have take := slice.focus (γ := γ) (a := advance a head) (g := g) hit
    rw [advance_add] at take
    simp only [walk,before lt,List.take_set,List.drop_set_of_lt lt]
    iintro ⟨H,L⟩
    ihave ⟨X,K⟩ := take $$ H
    iframe X
    iintro %y Y
    iframe L
    iapply K $$ %y Y
  · have index := (List.getElem?_eq_some_iff.mp pos).choose
    have le := Nat.le_of_not_lt lt
    have hit : (xs.drop (n-head))[i-(n-head)]? = some x := by
      rw [List.getElem?_drop,Nat.add_sub_of_le le,pos]
    simp only [walk,after start (show i ≤ n by omega) le,List.take_set_of_le le,
      List.drop_set,lt,↓reduceIte]
    iintro ⟨H,L⟩
    ihave ⟨X,K⟩ := slice.focus hit $$ L
    iframe X
    iintro %y Y
    iframe H
    iapply K $$ %y Y

theorem update (start : head < n) (fit : xs.length ≤ n) (pos : xs[i]? = some x)
    (h : Slot m (advance a (slot n head i)) b g .int .live (.num x)) (y : Int) :
    heap γ m ∗ walk γ a g n head xs ⊢ |==>
      (heap γ (put m (advance a (slot n head i)) b (.num y)) ∗ walk γ a g n head (xs.set i y)) := by
  iintro ⟨W,H⟩
  ihave ⟨X,K⟩ := focus start fit pos $$ H
  unfold integer
  imod write (w := .num y) h trivial $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe W
  iapply K $$ %y X

theorem overlap {d : Addr} {g' n' head' : Nat}
    (start : head < n) (fit : xs.length ≤ n) (hi : i < xs.length)
    (other : head' < n') (fits : ys.length ≤ n') (hj : j < ys.length)
    (same : advance a (slot n head i) = advance d (slot n' head' j)) :
    walk γ a g n head xs ∗ walk γ d g' n' head' ys ⊢ False := by
  have borrow := focus (γ := γ) (a := a) (g := g) start fit (List.getElem?_eq_getElem hi)
  rw [same] at borrow
  iintro ⟨X,Y⟩
  ihave ⟨U,-⟩ := borrow $$ X
  ihave ⟨V,-⟩ := focus other fits (List.getElem?_eq_getElem hj) $$ Y
  unfold integer
  iapply Indexed.exclusive $$ [$U $V]

def rotated (q : Buffer Int) := q.cells.drop q.head ++ q.cells.take q.head
def spare (q : Buffer Int) := (rotated q).drop q.count

theorem extent (rep : Represents q n xs) : (rotated q).length = n := by
  have := rep.head
  simp only [rotated,List.length_append,List.length_take,List.length_drop,rep.extent]
  omega

private theorem spare_length (rep : Represents q n xs) : (spare q).length = n - xs.length := by
  rw [spare,List.length_drop,extent rep,rep.count]

private theorem position (rep : Represents q n xs) (lt : i < n) :
    (rotated q)[i]? = q.cells[slot n q.head i]? := by
  have start := rep.head
  have len : (q.cells.drop q.head).length = n - q.head := by rw [List.length_drop,rep.extent]
  unfold rotated
  by_cases first : i < n-q.head
  · rw [List.getElem?_append_left (by omega),List.getElem?_drop,before first]
  · rw [List.getElem?_append_right (by omega),len,after start (by omega) (by omega),
      List.getElem?_take_of_lt (by omega)]

theorem order (rep : Represents q n xs) : rotated q = xs ++ spare q := by
  have occupied : (rotated q).take q.count = xs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < xs.length
    · rw [rep.count,List.getElem?_take_of_lt hi,
        position rep (Nat.lt_of_lt_of_le hi rep.bound),rep.atIndex i hi]
    · rw [rep.count,List.getElem?_take_eq_none (by omega),List.getElem?_eq_none (by omega)]
  exact (List.take_append_drop q.count (rotated q)).symm.trans
    (congrArg (· ++ spare q) occupied)

/-- A push consumes exactly the next spare cell. Its tail retains the
same order and values, including across the physical boundary. -/
theorem spare_append (rep : Represents q n xs) (room : xs.length < n) (y : Int) :
    spare (q.append y) = (spare q).tail := by
  have next := rep.append room y
  apply List.ext_getElem?
  intro j
  by_cases valid : xs.length+1+j < n
  · simp only [spare,List.tail_drop,List.getElem?_drop,next.count,rep.count,
      List.length_append,List.length_singleton]
    rw [position next valid,position rep valid]
    apply rep.append_frame
    exact fun eq => (by omega : xs.length+1+j ≠ xs.length)
      (slot_injective rep.head valid room eq)
  · have stop : (spare (q.append y)).length ≤ j := by
      rw [spare_length next,List.length_append,List.length_singleton]; omega
    have done : (spare q).tail.length ≤ j := by rw [List.length_tail,spare_length rep]; omega
    rw [List.getElem?_eq_none stop,List.getElem?_eq_none done]

/-- The spare suffix is lent too. No allocation owner is consumed here. -/
theorem expose (rep : Represents q n xs) :
    slice γ a g q.cells ⊣⊢
      walk γ a g n q.head xs ∗ walk γ a g n (slot n q.head xs.length) (spare q) := by
  have fits := rep.bound
  have joined := split (γ := γ) (a := a) (g := g) (xs := xs) (ys := spare q)
    rep.head (by rw [spare_length rep]; omega)
  rw [← order rep] at joined
  rw [← joined.to_eq]
  have start := rep.head
  have hi : n-q.head = (q.cells.drop q.head).length := by simp [rep.extent]
  simp only [walk,rotated,hi,List.take_append_length,List.drop_append_length]
  have left := slice.split (γ := γ) (a := a) (g := g) (q.cells.take q.head) (q.cells.drop q.head)
  have right := slice.join (γ := γ) (a := a) (g := g) (q.cells.take q.head) (q.cells.drop q.head)
  rw [List.take_append_drop,List.length_take,rep.extent,Nat.min_eq_left (by omega)] at left right
  constructor
  · iintro H
    ihave ⟨L,R⟩ := left $$ H
    iframe
  · iintro ⟨R,L⟩
    iapply right $$ [$L $R]

/-- Frame exactly one ticket. The array may be larger than the borrow. -/
theorem withOwner (rep : Represents q n xs) (kind : Storage) (size : Nat) :
    owner γ a.block kind .int size ∗ slice γ a g q.cells ⊣⊢
      owner γ a.block kind .int size ∗ walk γ a g n q.head xs ∗
        walk γ a g n (slot n q.head xs.length) (spare q) := by
  rw [(expose rep).to_eq]
  constructor <;> exact fun _ _ => id

theorem full (rep : Represents q n xs) (filled : xs.length = n) :
    slice γ a g q.cells ⊣⊢ walk γ a g n q.head xs := by
  have none : spare q = [] := List.length_eq_zero_iff.mp (by rw [spare_length rep,filled]; omega)
  rw [(expose rep).to_eq,none,empty.to_eq]
  constructor
  · iintro ⟨H,-⟩; iexact H
  · iintro H; iframe

/-- This queue owns its own object and members. The caller can frame
the backing array's storage ticket around every operation. -/
def representation (s : Queue.Site) (g n : Nat) (γ : GName) (xs : List Int) := iprop(
  ∃ q : Buffer Int, ⌜Represents q n xs⌝ ∗ Queue.fields γ s q ∗
    (walk γ s.base g n q.head xs ∗ walk γ s.base g n (slot n q.head xs.length) (spare q)) ∗
    Queue.storage γ s)

theorem representation_eq : representation = Queue.representation := by
  funext s g n γ xs
  apply BIBase.BiEntails.to_eq
  unfold representation Queue.representation
  constructor
  · iintro ⟨%q,%rep,F,W,S⟩
    iexists q
    iframe F S
    isplitr
    · ipureintro; exact rep
    iapply (expose rep).2 $$ W
  · iintro ⟨%q,%rep,F,W,S⟩
    iexists q
    iframe F S
    isplitr
    · ipureintro; exact rep
    iapply (expose rep).1 $$ W

def view : Queue.View := {Queue.concrete with own := representation}

theorem view_eq : view = Queue.concrete := by
  rw [view,representation_eq]
  rfl
end Theseus.Framework.Wrapped
