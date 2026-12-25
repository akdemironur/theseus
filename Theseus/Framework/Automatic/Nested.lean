import Theseus.Framework.Automatic.Early
import Theseus.Framework.Automatic.Composition

/-! A returning branch enters an empty lexical scope. A method in its
return expression may change the receiver and spend fresh slots. Recover
the updated inventory after the return jump leaves the empty scope. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {T : Table α} {S : Table β} {f : α → β} {L : Ledger β}
  {p : Program} {n cost d : Nat} {a b : α} {xs ys zs : List β}
  {e : Expr} {v : Value} {key : String} {ss : List Stmt} {x z : Int}

def Returning (L : Ledger β) (p : Program) (xs : List β) (n : Nat) (e : Expr)
    (v : Value) (ys : List β) (cost : Nat) :=
  ∀ {m rest} (γ : GName) (k : Code) (vs : Stack), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (.eval e :: .jump .ret :: .leave :: k) vs m.enter)
      m (L.resources γ xs) k vs (result L ys rest (n+cost) γ (.ret v))

namespace Table

theorem Operation.returning {ready : List β → Prop} (op : T.Operation p key a n e v b cost)
    (h : Inclusion T S f) (cut : Edit S.id key (f a) (f b) xs zs zs ys)
    (same : S.scope xs = S.scope ys) (apart : S.separate ys) (order : ready ys) :
    Returning (S.bookWith ready) p xs n e v ys cost := by
  intro m rest γ k vs ok ordinary
  refine transactWith (T := S) (ready := ready) (old := [f a]) (new := [f b]) (zs := zs)
    ok cut.before cut.after apart order ?_
  intro _
  have located := accessed (forget ok) cut
  have loc : S.loc (f a) = T.loc a := by simp only [Table.loc,h.root]
  rw [loc] at located
  have live := extract cut.before (forget ok)
  rw [h.valid] at live
  have inner : T.valid m.enter a := T.keep live (fun _ _ => rfl) ok.zero ok.runtime
  have outside : ¬ T.book.owns [a] 0 := by
    rintro ⟨u,mem,owned⟩
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,alive⟩ := T.present live owned
    cases alive.symm.trans ok.zero
  have shift : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) ok.runtime
  have enter : S.bundle γ [f a] = T.bundle γ [a] := h.bundle γ [a]
  have exit : S.bundle γ [f b] = T.bundle γ [b] := h.bundle γ [b]
  intro hist post R next
  rw [enter]
  iintro ⟨W,A,Z⟩
  ihave H := shift $$ W
  iapply (op γ (.jump .ret :: .leave :: k) vs inner located ok.size ok.zero ok.runtime
    ordinary hist post R ?_) $$ [$H $A $Z]
  intro actual out events
  unfold effect localEffect at next
  iintro ⟨W,⟨%facts,B⟩,Z⟩
  obtain ⟨rfl,rfl,sc,rt,patch⟩ := facts
  obtain ⟨blocks,scopes⟩ := out
  change scopes = {} :: m.scopes at sc
  subst scopes
  let mid : Memory := ⟨blocks,m.scopes⟩
  have zero : mid.blocks[0]? = some none :=
    (patch.idle 0 (Nat.pos_of_ne_zero ok.nz) outside).trans ok.zero
  have restored : Patch T.book [a] [b] m mid cost :=
    ⟨fun u mem => T.keep (patch.live u mem) (fun _ _ => rfl) zero ok.runtime,
     patch.size,patch.idle,patch.paid,patch.added⟩
  have back : heap γ ⟨blocks,{} :: m.scopes⟩ ⊢ heap γ mid := heap.transport (fun _ _ h => h) ok.runtime
  have jump : To p (resume (.jump .ret :: .leave :: k) vs (.value v) ⟨blocks,{} :: m.scopes⟩)
      (resume k vs (.ret v) mid) := Arguments.jumpScope rfl
  ihave V := back $$ W
  iapply jump.wp (next (.ret v) mid []) $$ [$V $Z B]
  rw [exit]
  iframe B
  ipureintro
  have names : m.scopes = S.scope xs :: rest := ok.scopes
  exact ⟨rfl,rfl,names.trans (congrArg (· :: rest) same),ok.runtime,h.patch restored⟩

end Table

/-- The nested return consumes any expression producing a return value,
    including calls which change ownership or allocate private slots. -/
theorem Run.innerExpression (read : Returning L p xs n e (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some e)] :: ss) x := by
  subst z
  intro γ Q m finish before
  let k := ss.map Instr.exec ++ End.normal.suffix
  have go : To p (.live (.exec (.block [.ret (some e)]) :: k) [] m)
      (.live (.eval e :: .jump .ret :: .leave :: k) [] m.enter) :=
    Arguments.block.trans (Segment.one rfl rfl)
  apply go.wp
  refine (read γ k [] before (End.normal.ordinary ss)).use ?_
  intro exit mid w
  unfold result
  iintro ⟨W,%facts,A⟩
  obtain ⟨rfl,rfl,current⟩ := facts
  simp only [resume,List.append_nil]
  iapply (earlyJump ss).wp (cleanup.returned current space finish) $$ [$W $A]

theorem Run.innerCall {i : Info} {name : String} {args : List Expr}
    (read : Returning L p xs n (.call i name args) (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some (.call i name args))] :: ss) x :=
  Run.innerExpression read answer cleanup space

end Theseus.Framework.Automatic
