import Theseus.Library.RefArray.Client
import Theseus.Library.RefArray.ScalarModel
import Theseus.Library.Queue.ClientArray

/-! Integer caller. Each address is determined by a successful local
declaration. The two pointees survive the aggregate and its array.
The lexical scope then expires both pointees together. -/
namespace Theseus.Library.RefArray.Caller.Numbers
open Logic Logic.Indexed Logic.Indexed.Automatic

def pre (g : File) (a b : Int) :=
  [Automatic.Site.localInt g.lhs g.literalX a, Automatic.Site.localInt g.rhs g.literalY b]

def left (g : File) : Automatic.Site := ⟨g.lhs,({} : Memory).blocks,{},[{}]⟩
def right (g : File) (a : Int) : Automatic.Site :=
  ⟨g.rhs,((left g).install ((left g).liveInt a)).blocks,
    {names := [(g.lhs,(left g).addr)],owned := [(left g).blocks.size]},[{}]⟩

def localAt (g : File) (a b : Int) : Local :=
  let q := right g a
  g.localAt (q.install (q.liveInt b)).blocks
    {names := (g.rhs,q.addr)::q.scope.names,owned := q.blocks.size::q.scope.owned}

variable {g : File} {a b : Int} {d : Template} {mid : List Bool} {choice : Bool} {p : Program}

theorem bounds :
    (left g).blocks.size < (right g a).blocks.size ∧
    (right g a).blocks.size < (localAt g a b).extent := by
  simp [Local.extent,localAt,File.localAt,right,Automatic.Site.install]

theorem earlier : (localAt g a b).Earlier := by
  constructor
  · intro i mem
    change i ∈ [(right g a).blocks.size,(left g).blocks.size] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    obtain ⟨x,y⟩ := bounds (g := g) (a := a) (b := b)
    omega
  · intro e mem; exact False.elim (List.not_mem_nil mem)

theorem left_slot : Number.live (localAt g a b).data.before ⟨(left g).addr,0,a⟩ := by
  refine ⟨(left g).liveInt a,⟨Nat.one_ne_zero,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    rfl,rfl,rfl⟩
  simp [localAt,File.localAt,Automatic.Site.before,right,Automatic.Site.install,
    Automatic.Site.addr,Array.getElem?_push]

theorem right_slot : Number.live (localAt g a b).data.before ⟨(right g a).addr,0,b⟩ :=
  ⟨(right g a).liveInt b,⟨by change 2 ≠ 0; decide,(right g a).present _,
    Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,rfl,rfl,rfl⟩

theorem pair (req : Request d g mid choice) (room : 6 + g.tail.cost ≤ 2^31) :
    Pair (localAt g a b) integers g ⟨(left g).addr,0,a⟩ ⟨(right g a).addr,0,b⟩ := by
  obtain ⟨x,y⟩ := bounds (g := g) (a := a) (b := b)
  refine ⟨⟨left_slot,Ne.symm (Nat.ne_of_lt (Nat.lt_trans x y)),?_⟩,
    ⟨right_slot,Ne.symm (Nat.ne_of_lt y),?_⟩,by omega,rfl,⟨rfl,rfl⟩,earlier,room⟩
  · intro c
    simp [localAt,File.localAt,Automatic.Site.install,Memory.lookup,List.lookup,right,integers,
      beq_eq_false_iff_ne.mpr req.names.2.1,beq_eq_false_iff_ne.mpr req.names.1]
    rfl
  · intro c
    simp [localAt,File.localAt,Automatic.Site.install,Memory.lookup,List.lookup,integers,
      beq_eq_false_iff_ne.mpr req.names.2.2.1]
    rfl

theorem start (ha : Fits a) (hb : Fits b) (k : Code) :
    To p (.live ((pre g a b).map Instr.exec ++ k) [] ({} : Memory).enter)
      (.live k [] (localAt g a b).data.before) := by
  have first := Automatic.Site.declareInt (p := p) (s := left g) (loc := g.literalX)
    Nat.one_ne_zero (by change 1 < 2^31; decide) ha
  have second := Automatic.Site.declareInt (p := p) (s := right g a) (loc := g.literalY)
    (by change 2 ≠ 0; decide) (by change 2 < 2^31; decide) hb
  exact (first _ _).trans (second _ _)

private theorem release {c : Block} {bs : Array (Option Block)} {n : Nat} {sc : List Scope}
    (simple : ScalarExit.SimpleAs c d.ptr) :
    Method.release ⟨Object.holes (bs.push (some c)) n,sc⟩ bs.size =
      ⟨Object.holes bs (n+1),sc⟩ := by
  have pos : (Object.holes (bs.push (some c)) n).size ≠ 0 := by
    rw [Object.holes_size,Array.size_push]; omega
  obtain ⟨⟨auto,whole,els,pending,fields⟩,_⟩ := simple
  cases eq : (Object.holes (bs.push (some c)) n).size with
  | zero => contradiction
  | succ _ =>
    simp [Method.release,LocalRetire.current,Memory.expire,eq,Memory.retire,whole,
      els,pending,fields,LocalRetire.clear]
    cases c
    simp_all

private theorem leave {m : Memory} {sc : Scope} {i j y x : Nat}
    (scope : m.scopes = [sc,{}]) (ids : sc.owned = [i,j,y,x]) :
    m.leave = Method.release (Method.release (Method.release
      (Method.release ⟨m.blocks,[{}]⟩ i) j) y) x := by
  unfold Memory.leave
  simp only [scope,ids]
  rfl

theorem expire {c : Block} {n : Nat} (simple : ScalarExit.SimpleAs c d.ptr) :
    ((localAt g a b).released d c n).leave =
      ⟨Object.holes ({} : Memory).blocks (n+5),[{}]⟩ := by
  let f := localAt g a b
  let out := Memory.mk (Object.holes (f.data.blocks.push (some c)) (n+2)) [{}]
  have gone : out.blocks[f.extent+1]? = some none := by
    have pad := Changes.holes (f.data.install c) (n+2) (fun _ => False)
    exact pad.retired _ (by simp [Automatic.Site.install,Local.extent]) (by
      simp [Automatic.Site.install,Local.extent,Object.holes_size])
  have drop : Method.release out (f.extent+1) = out := by
    cases eq : out.blocks.size <;> simp [Method.release,Memory.expire,Memory.retire,gone,eq]
  have scope : (f.released d c n).scopes = [f.scheduled,{}] := Local.Earlier.scopes earlier
  have ids : f.scheduled.owned = [f.extent+1,f.extent,(right g a).blocks.size,(left g).blocks.size] := rfl
  rw [leave scope ids]
  have drop' : Method.release ⟨(f.released d c n).blocks,[{}]⟩ (f.extent+1) = out := drop
  rw [drop']
  have cut := release (bs := f.data.blocks) (n := n+2) (sc := [{}]) simple
  change Method.release out f.extent = _ at cut
  rw [cut]
  have rightExit := LocalRetire.release (bs := (right g a).blocks) (n := n+3)
    (b := (right g a).liveInt b) (s := [{}]) (by constructor <;> rfl) rfl
  change Method.release ⟨Object.holes f.data.blocks (n+3),[{}]⟩ (right g a).blocks.size = _ at rightExit
  rw [rightExit]
  exact LocalRetire.release (bs := (left g).blocks) (n := n+4)
    (b := (left g).liveInt a) (s := [{}]) (by constructor <;> rfl) rfl

theorem exit (n : Nat) (answer : Int) : Exit p (localAt g a b) d n answer := by
  intro c simple
  let f := localAt g a b
  let out := Memory.mk (Object.holes ({} : Memory).blocks (n+5)) [{}]
  have code : f.tail ending = .expire :: ending := by
    simp [Local.tail,Local.pending,f,localAt,File.localAt,Memory.interleaveExits]
  rw [code]
  refine ⟨out,[],Segment.one ?_ rfl,rfl,?_⟩
  · change [State.live ending [.num answer] (f.released d c n).leave] = _
    rw [expire simple]
  intro j slot here
  have move : Changes ({} : Memory) out (n+5) (fun _ => False) := Changes.holes _ _ _
  by_cases bound : j < ({} : Memory).blocks.size
  · rw [move.same j bound id] at here
    cases j <;> simp at here
  · have gone := move.retired j (Nat.le_of_not_lt bound) (Array.getElem?_eq_some_iff.mp here).choose
    cases gone.symm.trans here

theorem prepared (req : Request d g mid choice) (ha : Fits a) (hb : Fits b)
    (room : 6 + g.tail.cost ≤ 2^31) : Prepared p d g integers (pre g a b) a b :=
  ⟨_,_,_,rfl,rfl,pair req room,start ha hb,exit _⟩

theorem verify {V : View Number} (entry : Entry p d g integers mid (pre g a b))
    (req : Request d g mid choice) (ha : Fits a) (hb : Fits b) (room : 6 + g.tail.cost ≤ 2^31)
    (spec : Spec p d V integers) (setup : Setup p d V integers) :
    VerifiedMain p (· = pick a b choice) (fun _ => False) :=
  Caller.verify entry req (prepared req ha hb room) spec setup

end Theseus.Library.RefArray.Caller.Numbers
