import Theseus.Library.Ring.IteratorSource

/-! Physical slots for a directly constructed iterator result. In a
named return the caller reserved the root before the invocation. The
two member allocations and the three constructor parameters follow
the final argument evaluation in all cases. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed
variable (f : IteratorResult) (a : Addr) (j : Nat)

def reserved : Block :=
  {storage := .auto,size := 1,ty := some (.record iteratorName),fill := .uninit,cells := ∅
   phase := match f.dest with | .named _ => .reserved | _ => .live
   localDecl := match f.dest with | .named id => some id | _ => none}

def rootBlock (phase : Phase) : Block :=
  {f.reserved with
    phase,recordBytes := 16,
    fields := [⟨indexId,false,some f.site.index,0⟩,⟨parentId,false,some f.site.parent,8⟩]}

def pending (ty : Ty) (offset : Nat) : Block :=
  {storage := .member,phase := .reserved,ty := some ty,size := 1,
   fill := .uninit,cells := ∅,position := some (f.root,offset)}

def initialized (ty : Ty) (offset : Nat) (v : Value) : Block :=
  {f.pending ty offset with phase := .live,cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def initial : Memory :=
  match f.dest with
  | .named _ => ⟨f.bs.push (some f.reserved),{f.caller with owned := [f.root]} :: f.rest⟩
  | _ => f.before.enter

def params : Scope := Method.scope .none f.initial.blocks.size
def outer : List Scope := {} :: f.params :: f.caller :: f.rest
def launchScope : Scope := {owned := [f.root]}
def baseScopes : List Scope := f.launchScope :: f.outer

def pair (receiver : Option Block) (rootBlock : Block) : Object.StorageMap :=
  match f.dest with
  | .named _ => (f.bs.push (some rootBlock)).push receiver
  | .first => (f.bs.push receiver).push (some rootBlock)
  | .past _ => ((f.bs.push receiver).push none).push (some rootBlock)

theorem pair_size (r : Option Block) (b : Block) : (f.pair r b).size = f.start := by
  unfold pair start
  cases f.dest <;> simp

def header := f.pair (some (Method.self ringName a)) (f.rootBlock .constructing)

def indexAt (ready : Bool) : Block :=
  if ready then f.initialized .ulong 0 (.num j) else f.pending .ulong 0

def parentAt (ready : Bool) : Block :=
  if ready then f.initialized (.ptr (.record ringName)) 8 (.ptr a)
  else f.pending (.ptr (.record ringName)) 8

def objects (index parent : Block) : Object.StorageMap :=
  ((f.header a).push (some index)).push (some parent)

def started : Memory := ⟨f.objects a (f.indexAt 0 false) (f.parentAt a false),f.baseScopes⟩

def self := Method.self iteratorName f.site.loc
def indexArg := Method.param .ulong (.num j)
def parentArg := Method.param (.ptr (.record ringName)) (.ptr a)

def ctorScope : Scope :=
  {names := [("d4",⟨f.start+4,0⟩),("d3",⟨f.start+3,0⟩),("this",⟨f.start+2,0⟩)],
   owned := [f.start+4,f.start+3,f.start+2]}

def stage (index parent : Bool) : Memory :=
  ⟨(((f.objects a (f.indexAt j index) (f.parentAt a parent)).push (some f.self)).push
    (some (indexArg j))).push (some (parentArg a)),f.ctorScope :: f.baseScopes⟩

def allocated (receiver : Option Block) (phase : Phase) : Object.StorageMap :=
  (((((f.pair receiver (f.rootBlock phase)).push (some (f.indexAt j true))).push
    (some (f.parentAt a true))).push none).push none).push none

def completed : Memory :=
  ⟨f.allocated a j (some (Method.self ringName a)) .constructing,f.baseScopes⟩

def current (scopes : List Scope) : Memory :=
  ⟨f.allocated a j (some (Method.self ringName a)) .live,scopes⟩

def after : Memory := ⟨f.allocated a j none .live,f.scheduled :: f.rest⟩

theorem cost : f.start + 5 = f.bs.size + f.dest.cost := by
  unfold start
  cases f.dest <;> rfl

theorem root_lt : f.root < f.start := by
  unfold root start
  cases f.dest <;> simp only <;> omega

theorem rootAt (r : Option Block) (b : Block) : (f.pair r b)[f.root]? = some (some b) := by
  unfold pair root
  cases f.dest <;> simp (disch := omega) only [ite_eq_right,Nat.add_zero,Array.getElem?_push,Array.size_push] <;> rfl

theorem after_size : (f.after a j).blocks.size = f.bs.size + f.dest.cost := by
  simp only [after,allocated,Array.size_push,pair_size]
  exact f.cost

theorem after_constructed : f.Constructed (f.after a j) := by
  refine ⟨rfl,f.after_size a j,?_,?_⟩
  · intro i lt
    simp only [after,allocated,pair]
    cases f.dest <;> simp (disch := omega) only [ite_eq_right,Array.getElem?_push,Array.size_push]
  · intro i lo hi ne
    rw [f.after_size] at hi
    simp only [owns,root,start] at ne
    simp only [after,allocated,pair]
    cases h : f.dest <;> simp only [h,Destination.cost] at hi ne
    all_goals simp only [Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split

end Theseus.Library.Ring.IteratorResult
