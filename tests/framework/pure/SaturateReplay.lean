import tests.framework.pure.SaturateSites
import Theseus.Framework.Saturate

/-! Replay only. The optional optimizer is absent from the import graph. -/
namespace Theseus.Tests.Islands.Replay
open Framework.Saturate

def headLeft : Tree := .outer (.join (.outer (.join .first .one)) .second)
def headRight : Tree := .outer (.join .first (.join .second .one))
def turnLeft : Tree := .join (.outer (.cons .first)) .second
def turnRight : Tree := .join (.outer .first) (.cons .second)

def headPath : Proof :=
  .via (.via (.law headLeft) (.congr .outer (.law (.join (.join .first .one) .second))))
    (.congr .outer (.congr (.right .first) (.law (.join .one .second))))

def turnPath : Proof :=
  .via (.via (.congr (.left .second) (.law (.outer (.cons .first))))
      (.law (.join (.join (.outer .first) .one) .second)))
    (.congr (.right (.outer .first)) (.law (.join .one .second)))

theorem advance : Advance :=
  Proof.replay (k := .offset) (a := headLeft) (b := headRight) (t := headPath) (by decide)

theorem progress : Reverse.Progress :=
  Proof.replay (k := .sequence) (a := turnLeft) (b := turnRight) (t := turnPath) (by decide)

open Library.Queue Library.Circular

theorem pop {p : Program} {m : Memory} {s : Site} {q : Buffer Int} {n : Nat}
    {x : Int} {xs : List Int} (link : Header.Linked library p) (inside : Inside m s q)
    (rep : Represents q n (x::xs)) (limit : n ≤ 1073741824) : Pop.VC p m q n xs :=
  Pop.checked advance link inside rep limit

open Library.IntList

theorem reverse {p : Program} {m : Memory} {s : Library.IntList.Site} {node : Node}
    {todo done all : List Node} {holes : Nat} (link : Header.Linked Library.IntList.library p)
    (turn : Turn m s (node::todo) done) (space : m.blocks.size + 2 + holes < 2^31)
    (order : (node::todo).reverse ++ done = all.reverse) :
    Reverse.VC p m s node todo done all holes :=
  Reverse.checked progress link turn space order

end Theseus.Tests.Islands.Replay
