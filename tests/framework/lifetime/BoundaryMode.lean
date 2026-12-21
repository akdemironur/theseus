import Theseus.Framework.LifetimeBoundary
import Theseus.Framework.BoundaryMode

namespace BoundaryReplay
open Theseus Logic Framework Framework.LifetimeBoundary
open scoped CoreLife.Validator

variable {p : Program} {m mid out : Memory} {e : Expr} {fn : String} {i : Info} {g : LifetimeBoundary.Target}
  {code k : Code} {vs stack : Stack} {z : Int}

theorem call (arg : Source.Reads p (Source.Access m) e z)
    (direct : isVirtual fn = false)
    (launch : invoke p i fn [0] (.drop :: k) (.num z :: vs) m = .live code stack out)
    (tail : Check p (.live code stack out) g) :
    Check p (.live (.exec (.eval (.call i fn [e])) :: k) vs m) g := by
  refine Check.step (To.step rfl rfl (Arguments.call1.trans
    ((arg m (fun _ _ fact => fact) _ _).trans (Segment.one ?_ rfl)))) tail
  change [(dispatch p (.invoke i fn [0]) (.drop :: k) (.num z :: vs) m).2] = _
  simp [dispatch,direct,launch]

theorem construct {f : Param} {a : Addr}
    (reserve : startLocal f (.construct i fn [e]) k vs m =
      .live (.eval (.construct i fn [e]) :: .initLocal i f a :: k) vs mid)
    (arg : Source.Reads p (Source.Access mid) e z)
    (launch : launchCtor p i fn [0] (.initLocal i f a :: k) (.num z :: vs) mid false =
      .live code stack out)
    (tail : Check p (.live code stack out) g) :
    Check p (.live (.exec (.decl f (.construct i fn [e])) :: k) vs m) g :=
  Check.step (To.step (congrArg (fun s => [s]) reserve) rfl
    (To.constructOne (arg _ (fun _ _ fact => fact)) launch)) tail

theorem finish {b : Block} {bs : List Batch}
    (route : bs = g.batches)
    (atThrow : m.blocks[g.location.block]? = some (some b))
    (storage : b.storage = .exception) (live : b.phase = .live)
    (same : out.blocks[g.location.block]? = some (some b))
    (context : g.suspended k vs out)
    (status : Boundary.At p g.payload (.live (.propagate g.exception :: k) vs out) g.result) :
    Finish p g m bs (.live (.propagate g.exception :: k) vs out) :=
  ⟨route,k,vs,out,b,rfl,atThrow,storage,live,same,context,status⟩

macro "replay_boundary" : tactic =>
  `(tactic| (
    repeat first
      | refine Check.step Arguments.block ?_
      | refine Check.step Arguments.seq ?_
      | refine Check.step Arguments.attempt ?_
      | refine Check.step (Arguments.declLit rfl rfl) ?_
      | (apply call
         case arg => cpp_boundary_read
         case direct => rfl
         case launch => cpp_ctor_eq)
      | (apply construct
         case reserve => cpp_ctor_eq
         case arg => cpp_boundary_read
         case launch => cpp_ctor_eq)
    apply Check.raise
    case arg => cpp_boundary_read
    case ty => rfl
    case runtime => lifetime_eq
    case alloc => cpp_ctor_eq
    case allowed => lifetime_eq
    case value => lifetime_eq
    case identity => lifetime_eq
    repeat first
      | (apply Process.leave
         case scan => cpp_ctor_eq
         case quiet => lifetime_eq)
      | (apply Process.abort
         case broken => cpp_pending)
    apply Process.done
    apply finish
    case route => lifetime_eq
    case atThrow => cpp_ctor_eq
    case storage => lifetime_eq
    case live => lifetime_eq
    case same => lifetime_eq
    case status =>
      first
        | (apply Boundary.At.blocked; lifetime_eq)
        | (apply Boundary.At.handled
           case payload => lifetime_eq
           case response => cpp_boundary_handler)))

end BoundaryReplay
