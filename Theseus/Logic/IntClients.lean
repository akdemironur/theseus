import Theseus.Logic.ReturnRules
import Theseus.Logic.ManySpec

/-! Generic entry and continuation rules for a reference and count call.
The invocation is left open to the client. -/
namespace Theseus.Logic

/-- Two independent arguments can be evaluated in either order. The
continuation receives the original formal order after gathering. -/
theorem Arguments.call2 {p : Program} {m : Memory} {i : Info} {f : String}
    {a b : Expr} {x y : Value} {k : Code} {vs : Stack} {C : State → Prop}
    (compose : ∀ s t, To p s t → C t → C s)
    (split : (∀ u, Step p .all (.live (.eval (.call i f [a,b]) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f [a,b]) :: k) vs m))
    (left : Eval p a m x m) (right : Eval p b m y m)
    (post : ∀ order args, gather order args = ([x,y], vs) →
      C (.live (.invoke i f order :: k) args m)) :
    C (.live (.eval (.call i f [a,b]) :: k) vs m) := by
  have all : ∀ xs, xs.Perm [a,b].zipIdx → C (.live (callCode i f xs ++ k) vs m) := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(a,0),(b,1)],[(b,1),(a,0)]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact compose _ _ ((left _ _).trans (right _ _))
        (post [0,1] (y :: x :: vs) rfl)
    · exact compose _ _ ((right _ _).trans (left _ _))
        (post [1,0] (x :: y :: vs) rfl)
  apply split
  intro u step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

namespace IntClients
open Arguments

private theorem chain {p : Program} {s t u : State} (h : To p s t) (g : To p t u) :
    To p s u := h.trans g

def x : Addr := ⟨1,0⟩
def count : Addr := ⟨2,0⟩

def reserved (id : String) : Block :=
  { storage := .auto, phase := .reserved, localDecl := some id, ty := some .int,
    size := 1, fill := .uninit, cells := ∅ }

def integer (id : String) (n : Int) : Block :=
  { reserved id with phase := .live, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num n) }

def first (id : String) (n : Int) : Memory :=
  ⟨#[none,some (integer id n)],[{ names := [(id,x)], owned := [1] },{}]⟩

structure MainLocations where
  x : String
  c : String
  call : String
  ref : String
  arg : String
  left : String
  right : String
  deriving Inhabited

/-- Source form of an integer client which passes the first local by
reference, passes the second local by value, then adds the result to the
second local. All declaration identities and both literals are parameters. -/
structure MainSource where
  loc : MainLocations
  fn : String
  xid : String
  cid : String
  yid : String
  n : Int
  k : Int
  xc : xid ≠ cid
  xy : xid ≠ yid
  cy : cid ≠ yid

variable {p : Program} (d : MainSource)

def mainInfo (atLoc : String) (cat : Cat := .prvalue) : Info := ⟨.int,cat,atLoc⟩
def mainRead (atLoc id : String) : Expr :=
  .cast (mainInfo atLoc) "LValueToRValue" (.var (mainInfo atLoc .lvalue) id)
def manyInfo := mainInfo d.loc.call
def manyBlock := integer d.xid d.n
def countBlock := integer d.cid d.k
def manyBefore : Memory :=
  ⟨#[none,some (manyBlock d),some (countBlock d)],
    [{ names := [(d.cid,count),(d.xid,x)], owned := [2,1] },{}]⟩
def manyMem : Memory :=
  ⟨#[none,some (manyBlock d),some (countBlock d),some (reserved d.yid)],
    [{ names := [(d.yid,⟨3,0⟩),(d.cid,count),(d.xid,x)], owned := [3,2,1] },{}]⟩
def manyAnswer := Expr.binary (mainInfo d.loc.left) "+"
  (mainRead d.loc.left d.yid) (mainRead d.loc.right d.cid)
def manyK : Code := [.initLocal (manyInfo d) ⟨d.yid,.int,false⟩ ⟨3,0⟩,
  .exec (.ret (some (manyAnswer d))), .leave, .endCall "main" .int]
def manyArg := Expr.var (mainInfo d.loc.ref .lvalue) d.xid
def countArg := mainRead d.loc.arg d.cid
def manyCall := Expr.call (manyInfo d) d.fn [manyArg d,countArg d]

def MainSource.func : Func :=
  ⟨"main",[],.int,.block [
    .seq [.decl ⟨d.xid,.int,false⟩ (.lit (mainInfo d.loc.x) d.n)],
    .seq [.decl ⟨d.cid,.int,false⟩ (.lit (mainInfo d.loc.c) d.k)],
    .seq [.decl ⟨d.yid,.int,false⟩ (manyCall d)],
    .ret (some (manyAnswer d))],false⟩

structure MainSource.Matches (p : Program) : Prop where
  main : p.funcs.find? (·.name == "main") = some d.func
  single : p.moduleLink = none

theorem MainSource.entry (defn : d.Matches p) :
    initial p = .live [.exec d.func.body,.endCall "main" .int] [] {} := by
  simp [initial, defn.main, defn.single]

theorem many_x : HasInt (manyMem d) x (manyBlock d) d.n :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem many_count : HasInt (manyMem d) count (countBlock d) d.k :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem many_shape : (manyBlock d).cells = (∅ : Std.TreeMap Nat Value).insert 0 (.num d.n) := rfl
theorem many_room : (manyMem d).blocks.size < 2^31 := by change 4 < 2^31; decide

private theorem literal_int (loc : String) {n : Int} (h : Fits n) :
    literal (mainInfo loc) n = .num n := by
  change convert .int n = _
  have z := arithmetic_int h
  simp [arithmetic] at z
  split at z <;> simp_all

theorem many_start (defn : d.Matches p) (nfit : Fits d.n) (kfit : Fits d.k) :
    To p (initial p) (.live (.eval (manyCall d) :: manyK d) [] (manyMem d)) := by
  rw [d.entry defn]
  refine chain Arguments.block (chain Arguments.seq ?_)
  refine chain (declLit (out := first d.xid d.n) rfl ?_) (chain Arguments.seq ?_)
  · rw [literal_int _ nfit]; rfl
  refine chain (declLit (out := manyBefore d) rfl ?_) ?_
  · rw [literal_int _ kfit]; rfl
  exact chain Arguments.seq (declCall rfl)

theorem many_via (defn : d.Matches p) (nfit : Fits d.n) (kfit : Fits d.k)
    (C : State → Prop)
    (compose : ∀ s t, To p s t → C t → C s)
    (split : ∀ i f args k vs m,
      (∀ u, Step p .all (.live (.eval (.call i f args) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f args) :: k) vs m))
    (post : ∀ order args, gather order args = ([.loc x,.num d.k], []) →
      C (.live (.invoke (manyInfo d) d.fn order :: manyK d) args (manyMem d))) :
    C (initial p) := by
  refine compose _ _ (many_start d defn nfit kfit)
    (Arguments.call2 compose (split _ _ _ _ _ _) (Eval.var ?_)
      (Eval.load (Eval.var ?_) (many_count d)) post)
  · simp [Memory.lookup, manyMem, List.lookup, beq_eq_false_iff_ne.mpr d.xy,
      beq_eq_false_iff_ne.mpr d.xc]
    rfl
  · simp [Memory.lookup, manyMem, List.lookup, beq_eq_false_iff_ne.mpr d.cy]
    rfl

def manyFinal (z : Int) : Memory :=
  { manyMem d with blocks := #[none,some (integer d.xid z),some (countBlock d),
    some (integer d.yid z),none] }

theorem count_preserved (z : Int) :
    HasInt (manyOut (manyMem d) x (manyBlock d) z) count (countBlock d) d.k :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem many_end (z : Int) (fits : Fits (z+d.k)) {b : Block}
    (frame : HasInt (manyOut (manyMem d) x (manyBlock d) z) count b d.k) :
    To p (.live (manyK d) [.num z] (manyOut (manyMem d) x (manyBlock d) z))
      (.final (.normal (z+d.k))) := by
  have y : HasInt (manyFinal d z) ⟨3,0⟩ (integer d.yid z) z :=
    ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have c : HasInt (manyFinal d z) count b d.k :=
    ⟨frame.nz,frame.idx,frame.present,frame.ty,frame.size,frame.live,frame.scalar,
     frame.cells,frame.runtime⟩
  have result : Eval p (manyAnswer d) (manyFinal d z) (.num (z+d.k)) (manyFinal d z) := by
    refine Eval.add rfl (fun _ _ => rfl)
      (Eval.load (Eval.var ?_) y) (Eval.load (Eval.var ?_) c) fits
    · simp [Memory.lookup, manyFinal, manyMem, List.lookup]
      rfl
    · simp [Memory.lookup, manyFinal, manyMem, List.lookup, beq_eq_false_iff_ne.mpr d.cy]
      rfl
  exact chain (initInt (out := manyFinal d z) rfl) (chain (Arguments.ret result)
    (chain (jumpScope rfl) (mainReturn rfl)))

end IntClients
end Theseus.Logic
