import Theseus.Library.Unique.Constructor
import Theseus.Library.Unique.Publish
import Theseus.Library.Unique.Methods

/-! The initial ownership comes either from an empty constructor or
from the caller's separately supplied asset. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem empty_spec (link : Header.Linked library p) : Empty p concrete := by
  intro γ f m i k vs pending type room
  obtain ⟨out,path,post,ok⟩ := empty (k := k) (vs := vs) link pending type room
  refine Rule.lift (out := out) (exit := .fall) path ?_
  dsimp only [created,View.own,concrete,targetOf,Option.map_none,asset]
  iintro H
  imod handle.create pending post ok $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,post,ok.layout,ok.target⟩

theorem adopt_spec (link : Header.Linked library p) : Adopt p concrete := by
  intro γ f m i h k vs pending type target room
  obtain ⟨out,path,post,ok⟩ := adopt (k := k) (vs := vs) link pending type target room
  refine Rule.lift (out := out) (exit := .fall) path ?_
  dsimp only [created,View.own,concrete]
  iintro ⟨W,R,A⟩
  imod handle.create pending post ok $$ [$W $R] with ⟨W,X⟩
  imodintro
  iframe W X A
  ipureintro
  exact ⟨rfl,rfl,post,ok.layout,ok.target⟩

end Theseus.Library.Unique
