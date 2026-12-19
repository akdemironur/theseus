import Theseus.Framework.RangeReads

/-! Compose arbitrary direct range contracts. Both the base expression
    and length are proved from the source. Prefix, suffix and other
    declarations are split off for the call and restored afterward. -/
noncomputable section
namespace Theseus.Framework.Buffer.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {ds : Ledger} {γ : GName}
  {xs : List Int} {id fn : String} {answer x y : Int} {arg len : Expr}
  {n : Nat} {info lhs rhs : Info} {ss : List Stmt}

def Pointer (p : Program) (id : String) (ds : Ledger) (xs : List Int)
    (e : Expr) (x : Int) : Prop :=
  ∀ m n, Ready m id ds xs n → Known m (table id ds xs) →
    0 ≤ x → x.toNat ≤ xs.length → Eval p e m (.ptr ⟨home id,x.toNat⟩) m

theorem Pointer.first (name : Lookup id ds xs id (home id)) (pos : 0 < xs.length)
    (ty : info.ty = .ptr .int) :
    Pointer p id ds xs (.cast info "ArrayToPointerDecay" (.var lhs id)) 0 :=
  fun _ _ ready _ _ _ => ready.decay name pos ty

theorem Pointer.add {idx : Expr}
    (name : Lookup id ds xs id (home id)) (pos : 0 < xs.length) (ty : lhs.ty = .ptr .int)
    (read : Observe p id ds xs idx x)
    (orders : ∀ k vs m, CoreLife.outgoing p
      (.live (.eval (.binary info "+" (.cast lhs "ArrayToPointerDecay" (.var rhs id)) idx)::k) vs m) =
       [.live (.eval (.cast lhs "ArrayToPointerDecay" (.var rhs id)) :: .eval idx ::
          .binary info "+" false :: k) vs m,
        .live (.eval idx :: .eval (.cast lhs "ArrayToPointerDecay" (.var rhs id)) ::
          .binary info "+" true :: k) vs m])
    :
    Pointer p id ds xs (.binary info "+" (.cast lhs "ArrayToPointerDecay" (.var rhs id)) idx) x := by
  intro m n ready owns nonnegative bound
  have r := ready.range (i := 0) (k := xs.length) (by simp)
  have off : m.offset (.ptr ⟨home id,0⟩) x = .ok (.ptr ⟨home id,x.toNat⟩) := by
    simpa [advance,Int.toNat_of_nonneg nonnegative] using r.offset bound
  have sum : binaryOp m info.ty "+" (.ptr ⟨home id,0⟩) (.num x) =
      .ok (m,.ptr ⟨home id,x.toNat⟩) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,off,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Eval.both (fun _ _ => orders _ _ _) (ready.decay name pos ty)
    (read _ _ ready owns) ?_ ?_
  · intro k vs
    change [applyBinary info "+" false k (.num x :: .ptr ⟨home id,0⟩ :: vs) m] = _
    simp [applyBinary,operands,sum]
  · intro k vs
    change [applyBinary info "+" true k (.ptr ⟨home id,0⟩ :: .num x :: vs) m] = _
    simp [applyBinary,operands,sum]

def part (xs : List Int) (i n : Nat) := (xs.drop i).take n
def patch (xs : List Int) (i n : Nat) (f : List Int → List Int) :=
  xs.take i ++ f (part xs i n) ++ xs.drop (i+n)

theorem ClientPlan.call {domain : List Int → Prop} {cost : Nat → Nat} {f : List Int → List Int}
    (spec : Contract p fn domain cost f)
    (base : Pointer p id ds xs arg x) (length : Observe p id ds xs len y)
    (low : 0 ≤ x) (size : 0 ≤ y) (bound : x.toNat + y.toNat ≤ xs.length)
    (valid : domain (part xs x.toNat y.toNat))
    (same : (f (part xs x.toNat y.toNat)).length = y.toNat)
    (room : n + cost y.toNat ≤ 2^31)
    (rest : ClientPlan p id ds (patch xs x.toNat y.toNat f) (n + cost y.toNat) ss answer) :
    ClientPlan p id ds xs n (.eval (.call info fn [arg,len]) :: ss) answer := by
  intro γ m r
  let a : Addr := ⟨home id,0⟩
  let b : Addr := ⟨home id,x.toNat⟩
  let left := xs.take x.toNat
  let mid := part xs x.toNat y.toNat
  let right := xs.drop (x.toNat + y.toNat)
  have pre : left.length = x.toNat := by simp [left]; omega
  have body : mid.length = y.toNat := by simp [mid,part]; omega
  have whole : left ++ (mid ++ right) = xs := by
    simp only [left,mid,right,part,← List.drop_drop,List.take_append_drop]
  have final : (patch xs x.toNat y.toNat f).length = xs.length := by
    simp [patch,same]; omega
  have start : advance a left.length = b := by simp [advance,a,b,pre]
  have split := slice.split (γ := γ) (a := a) (g := 0) left (mid ++ right)
  have join := slice.join (γ := γ) (a := a) (g := 0) left (f mid ++ right)
  have inner := slice.join (γ := γ) (a := b) (g := 0) (f mid) right
  rw [start] at split join
  rw [show (f mid).length = mid.length from same.trans body.symm] at inner
  rw [whole] at split
  let frame := iprop(slice γ a 0 left ∗ slice γ (advance b mid.length) 0 right ∗
    charge γ id ds xs.length)
  have get : heap γ m ∗ Owned γ id ds xs ⊢ ⌜Known m (table id ds xs)⌝ :=
    BIBase.Entails.trans (sep_mono_right Ownership) known
  apply To.wp (t := .live (.eval (.call info fn [arg,len]) :: .drop :: code ss) [] m)
  · exact Segment.one rfl rfl
  unfold Owned at get ⊢
  iintro H
  ihave %owns := get $$ H
  have count : Eval p len m (.num mid.length) m := by
    rw [body,Int.toNat_of_nonneg size]
    exact length _ _ r owns
  have run := spec γ m b 0 mid info arg len (base _ _ r owns low (by omega))
    count (r.range (by rw [body]; exact bound)) valid (by rw [r.count,body]; exact room)
    (.drop :: code ss) []
  iapply Rule.use (run.frame frame)
  · intro e out ev
    unfold frame
    iintro ⟨W,⟨%ok,X⟩,L,R,F⟩
    obtain ⟨rfl,rfl,h⟩ := ok
    rw [body] at h
    have resume := rest γ out (r.after h final)
    unfold Owned at resume
    rw [final] at resume
    unfold patch at resume
    rw [List.append_assoc] at resume
    have done : To p (.live (.drop :: code ss) [.unit] out) (.live (code ss) [] out) :=
      Segment.one rfl rfl
    ihave B := inner $$ [$X $R]
    ihave A := join $$ [$L $B]
    simp only [Logic.resume,List.append_nil]
    iapply done.wp resume
    iframe
  · unfold frame
    ihave ⟨W,X,F⟩ := H
    ihave ⟨L,B⟩ := split $$ X
    ihave ⟨M,R⟩ := slice.split mid right $$ B
    iframe


theorem Pointer.literal {idx : Info} {loc : String}
    (name : Lookup id ds xs id (home id)) (pos : 0 < xs.length) (ty : lhs.ty = .ptr .int)
    (read : Theseus.literal idx x = .num x) :
    Pointer p id ds xs (.binary ⟨.ptr .int,.prvalue,loc⟩ "+" (.cast lhs "ArrayToPointerDecay" (.var rhs id))
      (.lit idx x)) x :=
  Pointer.add name pos ty (Observe.literal read) (fun _ _ _ => rfl)

/-- Typed adapters expose the mathematical update and cost without
    revealing an implementation. A direct contract needs no adapter. -/
class Interface (S : Prop) (p : outParam Program) (fn : outParam String)
    (domain : outParam (List Int → Prop)) (cost : outParam (Nat → Nat))
    (update : outParam (List Int → List Int)) : Prop where
  expose : S → Contract p fn domain cost update

instance direct {domain : List Int → Prop} {cost : Nat → Nat}
    {update : List Int → List Int} :
    Interface (Contract p fn domain cost update) p fn domain cost update := ⟨fun proof => proof⟩

theorem contractOf {S : Prop} {domain : List Int → Prop} {cost : Nat → Nat}
    {update : List Int → List Int} [Interface S p fn domain cost update] (s : S) :
    Contract p fn domain cost update :=
  Interface.expose s

end Theseus.Framework.Buffer.Caller
