import Theseus.Logic.LoopResources
import Theseus.Logic.CountMain
import Theseus.Logic.RefSpec

/-! Public syntax predicates for counted reference loops and their clients.
The ID distinctness checks accompany the source data. The equalities use
the whole translated functions including ABI names and location strings. -/
namespace Theseus.Logic

def countedName (fn : String) : String := refName fn ++ "i"

def LoopSyntax (p : Program) (fn callee : String) : Prop :=
  ∃ d : ManyProof.Source,
    d.Matches p ∧ d.fn = countedName fn ∧ d.callee = refName callee

def LoopMainSyntax (p : Program) (fn : String) (n k : Int) : Prop :=
  ∃ d : IntClients.MainSource,
    d.Matches p ∧ d.fn = countedName fn ∧ d.n = n ∧ d.k = k

/-- Read incidental metadata only. The checked equality in
`LoopSyntax.check` covers the entire function, even fields ignored here. -/
structure LoopMeta where
  x : String
  count : String
  loc : ManyProof.Locations
  deriving Inhabited

def loopMeta (p : Program) (fn : String) : LoopMeta :=
  match p.funcs.find? (·.name == countedName fn) with
  | some ⟨_, [x,c], _, .block [
      .loop (.binary test _ _ zero)
        (.block [.eval (.call call _ [arg]),.eval (.unary dec _ _ count)]) _ _,
      .ret (some ret)],_⟩ =>
    ⟨x.id, c.id, test.atLoc, zero.info.atLoc, call.atLoc, arg.info.atLoc, dec.atLoc,
      count.info.atLoc, ret.info.atLoc⟩
  | _ => default

def loopSource (p : Program) (fn callee : String)
    (direct : isVirtual (countedName fn) = false) (plain : (loopMeta p fn).x ≠ "this")
    (distinct : (loopMeta p fn).x ≠ (loopMeta p fn).count) : ManyProof.Source :=
  let m := loopMeta p fn
  ⟨countedName fn,refName callee,m.x,m.count,m.loc,direct,plain,distinct⟩

theorem LoopSyntax.check {p : Program} {fn callee : String}
    (direct : isVirtual (countedName fn) = false) (plain : (loopMeta p fn).x ≠ "this")
    (distinct : (loopMeta p fn).x ≠ (loopMeta p fn).count)
    (code : (loopSource p fn callee direct plain distinct).Matches p) :
    LoopSyntax p fn callee :=
  ⟨_,code,rfl,rfl⟩

structure MainMeta where
  x : String
  count : String
  result : String
  loc : IntClients.MainLocations
  deriving Inhabited

def mainMeta (p : Program) : MainMeta :=
  match p.funcs.find? (·.name == "main") with
  | some ⟨_, _, _, .block [
      .seq [.decl x ex], .seq [.decl c ec],
      .seq [.decl y (.call call _ [arg1,arg2])],
      .ret (some (.binary result _ _ right))],_⟩ =>
    ⟨x.id, c.id, y.id, ex.info.atLoc, ec.info.atLoc, call.atLoc, arg1.info.atLoc,
      arg2.info.atLoc, result.atLoc, right.info.atLoc⟩
  | _ => default

def countMainSource (p : Program) (fn : String) (n k : Int)
    (xc : (mainMeta p).x ≠ (mainMeta p).count)
    (xy : (mainMeta p).x ≠ (mainMeta p).result)
    (cy : (mainMeta p).count ≠ (mainMeta p).result) : IntClients.MainSource :=
  let m := mainMeta p
  ⟨m.loc,countedName fn,m.x,m.count,m.result,n,k,xc,xy,cy⟩

theorem LoopMainSyntax.check {p : Program} {fn : String} {n k : Int}
    (xc : (mainMeta p).x ≠ (mainMeta p).count)
    (xy : (mainMeta p).x ≠ (mainMeta p).result)
    (cy : (mainMeta p).count ≠ (mainMeta p).result)
    (code : (countMainSource p fn n k xc xy cy).Matches p) :
    LoopMainSyntax p fn n k :=
  ⟨_,code,rfl,rfl,rfl⟩

macro "cpp_check_loop" : tactic =>
  `(tactic| refine LoopSyntax.check rfl (by decide) (by decide) rfl)

macro "cpp_check_counted_main" : tactic =>
  `(tactic| refine LoopMainSyntax.check (by decide) (by decide) (by decide) ⟨rfl,rfl⟩)

end Theseus.Logic
