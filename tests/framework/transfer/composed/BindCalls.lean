import PublicTrace
import Theseus.Framework.SelectionMode

/-! Bind two separately selected ordinary signed operations to the
    innermost literal and the two actual call sites in main. -/
namespace PublicCalls
open Theseus Theseus.Framework

variable {p : Program}

private def spelling (nt : Bool) : String :=
  if nt then "int (int) noexcept" else "int (int)"

/-- The spelling selects a unique ordinary definition before examining
    the call site. Check its modeled parameter mode, result and flags too. -/
structure Signed (table : Declarations p) (name : String) (nt : Bool)
    (d : Definition p) : Prop where
  selected : select table (.free name) (some (spelling nt)) = .ok d
  signature : d.signature = ⟨[(.int,false)],.int,nt,false⟩

private def operation (table : Declarations p) (name : String) (nt : Bool) :
    Except (List String) {d : Definition p // Signed table name nt d} :=
  match h : select table (.free name) (some (spelling nt)) with
  | .error errors => .error errors
  | .ok d =>
    if sig : d.signature = ⟨[(.int,false)],.int,nt,false⟩ then
      .ok ⟨d,h,sig⟩
    else .error ["wrong signed calling convention",name]

structure Bound (table : Declarations p) (inner outer : String) (n : Int) (nt mt : Bool) where
  main : Definition p
  first : Definition p
  second : Definition p
  site : Site
  selected : definition p "main" = .ok main
  root : main.key = "main"
  signature : main.signature = ⟨[],.int,false,false⟩
  left : Signed table inner nt first
  right : Signed table outer mt second
  plain : p.moduleLink = none
  body : main.fn.body = .block [.ret (some (site.expr first.key second.key n))]
  value : literal site.argument n = .num n
  types : site.inner.ty = .int ∧ site.outer.ty = .int ∧ site.argument.ty = .int

private def readLiteral (i : Info) (n : Int) :
    Except (List String) {_u : Unit // literal i n = .num n} :=
  match literal i n with
  | .num k =>
    if eq : k = n then .ok ⟨(),congrArg Value.num eq⟩
    else .error ["signed literal changes value"]
  | _ => .error ["expected integer literal"]

def bind (table : Declarations p) (inner outer : String) (n : Int)
    (innerNoexcept : Bool := true) (outerNoexcept : Bool := true) :
    Except (List String) (Bound table inner outer n innerNoexcept outerNoexcept) := do
  let a ← operation table inner innerNoexcept
  let b ← operation table outer outerNoexcept
  match noInit : p.moduleLink with
  | some _ => throw ["unexpected module initialization"]
  | none =>
    match selected : definition p "main" with
    | .error errors => throw errors
    | .ok d =>
      if root : d.key = "main" then
        if sig : d.signature = ⟨[],.int,false,false⟩ then
          match shape : d.fn.body with
          | .block [.ret (some (.call top second [.call sub first [.lit arg k]]))] =>
            if keys : first = a.val.key ∧ second = b.val.key then
              if input : k = n then
                if types : sub.ty = .int ∧ top.ty = .int ∧ arg.ty = .int then
                  let v ← readLiteral arg n
                  return ⟨d,a.val,b.val,⟨sub,top,arg⟩,selected,root,sig,a.property,b.property,noInit,
                    by rw [shape, keys.1, keys.2, input]; rfl,v.property,types⟩
                else throw ["wrong signed call types"]
              else throw ["different literal"]
            else throw ["different callee"]
          | _ => throw ["expected exactly two nested unary calls in main"]
        else throw ["wrong main signature"]
      else throw ["wrong entry key"]

namespace Bound
variable {table : Declarations p} {inner outer : String} {n : Int} {ni no : Bool}
    (q : Bound table inner outer n ni no)

theorem entry : Entry p q.site q.first.key q.second.key n := by
  refine ⟨?_,q.value,q.types⟩
  have h := q.main.found
  rw [q.root] at h
  simp only [initial,h,q.plain,q.body]
  rfl

theorem pending {a b : Result} (left : Contract p q.first.key n a)
    (right : Contract p q.second.key a.value b) (room : 1 + (a.slots + b.slots) ≤ 2^31) :
    Complete p (thenResult a b) :=
  client q.entry left right room

end Bound

theorem Entry.matches {s t : Site} {i j k l : String} {n m : Int}
    (x : Entry p s i j n) (y : Entry p t k l m) :
    i = k ∧ j = l ∧ n = m := by
  cases s
  cases t
  have eq := x.body.symm.trans y.body
  cases eq
  exact ⟨rfl,rfl,rfl⟩

#print axioms Bound.entry
#print axioms Bound.pending
#print axioms Entry.matches
end PublicCalls
