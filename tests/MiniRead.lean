import Theseus.Library.Mini.Read

-- An independent caller can use the rule without any concrete layout,
-- implementation body, source witness or execution proof.
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {v : Library.Mini.View} {s : Site} {q : Library.Mini.State}
  {m : Memory} {γ : GName} {k : Code} {vs : Stack} {i : Nat} {x : Item}

example (spec : Observers p v) (h : v.live s q m) (borrow : q.Borrow i x)
    (self index : Expr) (recv : Eval p self m (.ptr s.loc) m) (arg : Eval p index m (.num i) m)
    (ok : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) (c f r : Info) :
    Read γ p v s q m (.cast r "LValueToRValue" (.member f (.call c atName [self,index]) valueId))
      (.num x.value) 2 k vs := spec.readValue h recv ok borrow arg room

example (spec : Observers p v) (h : v.live s q m) (borrow : q.Borrow i x)
    (self index : Expr) (recv : Eval p self m (.ptr s.loc) m) (arg : Eval p index m (.num i) m)
    (ok : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) (c : Info) (pos : String) :
    Read γ p v s q m (.unary ⟨.ptr trackedTy,.prvalue,pos⟩ "&" false
      (.call c atName [self,index])) (.ptr x.loc) 2 k vs :=
  spec.readAddress h recv ok borrow arg room

-- A spare index cannot satisfy the accessor contract.
example (past : q.size ≤ i) : ¬ q.Borrow i x := fun b => Nat.not_lt_of_ge past b.within

-- Two incompatible payload claims at the same address cannot both be true.
example (a : Projection m x) (other : Int) (wrong : other ≠ x.value) :
    ¬ Projection m {x with value := other} := by
  intro b
  obtain ⟨d,field,load⟩ := a.member
  obtain ⟨f,field',load'⟩ := b.member
  cases Value.loc.inj (Except.ok.inj (field.symm.trans field'))
  exact wrong (Value.num.inj (Except.ok.inj (load'.symm.trans load)))
