import Spec

open Theseus Theseus.Framework Theseus.Logic
namespace App

/-- This unit checks with the implementation proof absent. -/
theorem caller (law : Provider program target) : Claim program := by
  refine Unary.implementWith (slots := 1) (ret := .bool) rfl rfl (by decide) ?_
  intro y fits valid m a param read rt pos room k vs
  refine Unary.Contract.call law fits valid ?_ rt pos room k vs
  exact Eval.cast (Eval.var param) (by decide) read

end App
