import Theseus.Framework.Sites
open Theseus Framework

-- A schema can use a location in several expressions. Repeated use
-- requires exactly the same imported source marker every time.
example (x : String) :
    Sites.associate [] ["a","a"] [x,x] = .ok [("a",x)] := by
  simp [Sites.associate,Sites.find]

example : accepted (Sites.associate [] ["a","a"] ["first","second"]) = false := rfl
example : accepted (Sites.associate [] ["a","b"] ["first"]) = false := rfl
example : accepted (Sites.associate [] ["a"] ["first","second"]) = false := rfl
example : accepted (Sites.collect [] [.skip] []) = false := rfl
