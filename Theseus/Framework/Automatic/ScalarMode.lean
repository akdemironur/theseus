import Theseus.Framework.Automatic.Mode
import Theseus.Framework.Automatic.Deferred

/-! Add automatic integer locals to a class interface. The registered laws
are independent of the class and the caller. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic

namespace Scalar

variable {α : Type}

/-- The oldest run of integers is retired by the final bulk expiration.
Other integers expire at their position between outstanding destructors. -/
def partition : List (α ⊕ Item) → List (α ⊕ Item) × List Item
  | [] => ([],[])
  | .inl a :: xs => let r := partition xs; (.inl a :: r.1,r.2)
  | .inr a :: xs =>
    match partition xs with
    | ([],tail) => ([],a::tail)
    | (b::bs,tail) => (.inr a :: b :: bs,tail)

theorem restore (xs : List (α ⊕ Item)) :
    (partition xs).1 ++ (partition xs).2.map Sum.inr = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl => exact congrArg (List.cons _) ih
    | inr =>
      simp only [partition]
      generalize partition xs = pair at *
      rcases pair with ⟨_|⟨b,bs⟩,tail⟩ <;> exact congrArg (List.cons _) ih

def scheduled (T : Table α) (xs : List (α ⊕ Item)) :=
  let S := T.sum table
  Memory.interleaveExits (S.scope xs).owned (S.scope xs).exits = (partition xs).1.map S.entry

def ledger (T : Table α) := (T.sum table).bookWith (scheduled T)

open Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem cleanup {T : Table α} {p : Program} {xs : List (α ⊕ Item)}
    (destroy : T.Destructor p) :
    Cleanup (ledger T) p xs ((T.sum table).charge xs) := by
  intro m rest γ k vs live sc rt room
  let S := T.sum table
  have separate : S.packedWith (scheduled T) γ xs ⊢
      ⌜S.separate xs ∧ scheduled T xs⌝ ∗ S.bundle γ xs := by
    cases xs with
    | nil =>
      simp only [Table.packedWith,Table.bundle]
      iintro _
      iframe
      ipureintro
      exact ⟨.nil,rfl⟩
    | cons => exact .rfl
  have inspect : heap γ m ∗ S.packedWith (scheduled T) γ xs ⊢
      ⌜S.separate xs ∧ scheduled T xs⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨F,-⟩ := separate $$ H
    iexact F
  apply Rule.inspect inspect
  rintro ⟨apart,order⟩
  refine Rule.consequence (P := S.bundle γ xs) (Q := fun e out _ =>
    iprop(⌜e = .fall ∧ Remaining S.book xs rest m out (S.charge xs)⌝)) ?_ ?_ ?_
  · have restored := restore xs
    unfold scheduled at order
    generalize partition xs = pair at restored order
    rcases pair with ⟨ys,zs⟩
    subst xs
    exact cleanupTail (ys := ys) (zs := zs) destroy order live sc rt room apart
  · iintro H
    ihave ⟨-,B⟩ := separate $$ H
    iexact B
  · intro e out events
    iintro %facts
    obtain ⟨rfl,gone⟩ := facts
    ipureintro
    exact ⟨rfl,gone.scopes,gone.size,gone.keep,gone.only⟩

end Scalar

structure WithInt {α : Type} (p : Program) (T : Table α) : Prop where
  destroy : T.Destructor p

namespace WithInt
variable {α : Type} {p : Program} {T : Table α} {n j : Nat} {x : Int}
  {id pos : String} {i l : Info}

@[cpp_ledger] def provider (state : WithInt p T) : Provider p (α ⊕ Scalar.Item) :=
  ⟨Scalar.ledger T,(T.sum Scalar.table).charge,Scalar.cleanup state.destroy⟩

@[cpp_operation] theorem declare (_ : WithInt p T) (fit : Fits x) (room : n < 2^31) :
    Scalar.table.Introduction p n (.seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,pos⟩ x)])
      ⟨id,n,x⟩ 1 := Scalar.declare fit room

@[cpp_operation] theorem read (_ : WithInt p T) :
    Scalar.table.Operation p id ⟨id,j,x⟩ n (.cast i "LValueToRValue" (.var l id))
      (.num x) ⟨id,j,x⟩ 0 := Scalar.read

open Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- The block for an early return adds one empty scope. Look up the
nearest binding before entry and use its integer fragment in the new
scope. No other stored value or destructor contract is inspected. -/
@[cpp_operation] theorem outer (_ : WithInt p T) {xs zs : List (α ⊕ Scalar.Item)}
    (cut : Edit (T.sum Scalar.table).id id (.inr ⟨id,j,x⟩) (.inr ⟨id,j,x⟩) xs zs zs xs) :
    Local (Scalar.ledger T) p xs n (.cast i "LValueToRValue" (.var l id)) x := by
  intro m rest γ before
  have lookup : m.enter.lookup id = .ok (.loc ⟨j,0⟩) :=
    Table.accessed (Table.forget before) cut
  have borrow : (Scalar.ledger T).resources γ xs ⊢ Scalar.resource γ ⟨id,j,x⟩ := by
    change iprop(Table.packedWith (T.sum Scalar.table) (Scalar.scheduled T) γ xs ⊢ _)
    refine BIBase.Entails.trans Table.separateWith ?_
    refine BIBase.Entails.trans (sep_mono_right (Table.perm (T := T.sum Scalar.table) cut.before)) ?_
    simp only [Table.bundle,Table.sum,Sum.elim,Scalar.table]
    iintro ⟨-,A,-⟩
    iexact A
  unfold Scalar.resource at borrow
  iintro ⟨W,P⟩
  ihave ⟨-,X⟩ := borrow $$ P
  ihave %fact := Indexed.agreement $$ [$W $X]
  obtain ⟨b,slot⟩ := fact
  ipureintro
  have same : Slot m.enter ⟨j,0⟩ b 0 .int .live (.num x) := { slot with }
  exact eval_read (Eval.var lookup) same (by intro eq; cases eq)

end WithInt
end Theseus.Framework.Automatic
