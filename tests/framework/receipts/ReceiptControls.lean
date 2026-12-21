import ReceiptCount
import ReceiptReset

namespace ReceiptCases
open Theseus.Framework.Revalidate
abbrev C := _root_.Count.Replay.external
abbrev R := _root_.OwnerReset.Replay.external

theorem wrongVersion (a : Count.Replay.Args) :
    ¬ Plan.Accepted count (Count.Replay.prior a) {C with version := 2} :=
  fun h => (by decide : ¬({C with version := 2} : File).allowed) h.limits

theorem foreign (a : Count.Replay.Args) :
    ¬ Plan.Accepted count (Count.Replay.prior a) R := by
  intro ok
  have same := congrArg Profile.subject ok.profile
  exact (by decide : R.profile.subject ≠ count.subject) same

theorem missing (a : Count.Replay.Args) :
    ¬ Plan.Loaded (Count.Replay.prior a) [1] :=
  Plan.Loaded.reject (by intro bad; contradiction)

theorem unknown (a : OwnerReset.Replay.Args) :
    ¬ Plan.Loaded (OwnerReset.Replay.prior a) [2] :=
  Plan.Loaded.reject (by intro bad; contradiction)

theorem trailing (a : OwnerReset.Replay.Args) :
    ¬ Plan.Loaded (OwnerReset.Replay.prior a) [1,0] := by
  apply Plan.Loaded.reject
  intro bad
  have same := congrArg Prod.snd (Option.some.inj
    (show some ((OwnerReset.Replay.prior a).answer,[0]) =
      some ((OwnerReset.Replay.prior a).answer,[]) from bad))
  contradiction

theorem swapped (a : Count.Replay.Args) :
    ¬ Plan.Loaded (Count.Replay.prior a) [2,1] := by
  apply Plan.Loaded.reject
  intro bad
  have same := congrArg (Option.map fun t : Count.Replay.plan.Answer × List Nat =>
    (t.1.2.2.1 : Option Candidate).map Candidate.cost) bad
  change some (some 1) = some (some 2) at same
  contradiction

theorem staleBindings (a : OwnerReset.Replay.Args) :
    ¬ Plan.Matches {OwnerReset.Replay.world a Pair.editB with substitution := [none]}
      (OwnerReset.Replay.prior a) :=
  fun now => now.fixed (by exact .head _)

theorem repriced (a : OwnerReset.Replay.Args) :
    ¬ Plan.Matches {OwnerReset.Replay.world a Pair.editB with
        policy := {OwnerReset.Replay.cfg with fuel := 0}} (OwnerReset.Replay.prior a) := by
  intro now
  have fuel := congrArg (fun x : OwnerReset.Replay.plan.Inputs =>
    (x.2.2.2.2.2 : Policy).fuel) now.reads
  change 0 = 2 at fuel
  contradiction

run_cmd do
  for f in [C,R] do
    let .ok back := File.parse f.render | throwError "receipt did not round trip"
    unless back = f do throwError "changed receipt"
    for bad in ["",f.render ++ " ",f.render ++ f.render,
        "{\"version\":1," ++ (f.render.drop 1).toString,
        "{\"unknown\":true," ++ (f.render.drop 1).toString,
        "{\"command\":\"arbitrary\"}\n",
        ({f with version := 0}).render,({f with ordinals := [256]}).render,
        ({f with ordinals := List.replicate 65 0}).render,String.ofList (List.replicate 65537 '0')] do
      if (File.parse bad).isOk then throwError "invalid receipt accepted"

#print axioms swapped
#print axioms trailing
#print axioms staleBindings
#print axioms repriced
end ReceiptCases
