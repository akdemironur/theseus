import Theseus.Logic.IntClients
import Theseus.Logic.ProofMode
import Theseus.Logic.Start

/-! Compose two declarations, a reference/count call and an integer
return expression. There is no assumption about the body of the callee. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI IntClients
local bi (IProp CppGF)

private theorem count_call {p : Program} {d : MainSource} {z : Int} {Q : Int → Prop}
    (effect : CountEffect p d.fn d.n d.k z) (fits : Fits (z+d.k)) (ret : Q (z+d.k))
    (γ : GName) (order : List Nat) (args : Stack)
    (gathered : gather order args = ([.loc x,.num d.k], [])) :
    world γ (manyMem d) ∗ point γ x 0 d.n ∗ point γ count 0 d.k ⊢
      wp p (.live (.invoke (manyInfo d) d.fn order :: manyK d) args (manyMem d)) []
        (results Q (fun _ => False)) := by
  have call := effect γ (manyInfo d) order args (manyK d) [] (manyMem d) x 0 gathered
    ((many_x d).canonical (many_shape d)) (many_room d)
  cpp_call call with (point γ count 0 d.k)
  intro e out word
  unfold intPost
  iintro ⟨W,⟨%post,X⟩,C⟩
  obtain ⟨rfl,⟨b,hx,rfl⟩,rfl⟩ := post
  have eq := hx.unique (many_x d)
  subst b
  -- The continuation's load of count uses the frame returned by the call.
  ihave %hc := agreement γ _ count 0 d.k $$ [$W $C]
  obtain ⟨_,preserved,_⟩ := hc
  have tail : ⊢ wp p (.live (manyK d) [.num z] (manyOut (manyMem d) x (manyBlock d) z))
      [] (results Q (fun _ => False)) := by
    apply To.wp (many_end d z fits preserved)
    apply wp_end
    unfold results
    iintro -
    ipureintro
    exact ret
  simp only [resume, List.append_nil]
  iapply tail

/-- Rule for `int x = n; int c = k; int y = fn(x,c); return y + c;`.
It frames the second local across the call and checks both argument and
addition orders. -/
theorem counted_main {p : Program} {d : MainSource} {z : Int} {Q : Int → Prop}
    (defn : d.Matches p) (nfit : Fits d.n) (kfit : Fits d.k)
    (effect : CountEffect p d.fn d.n d.k z) (fits : Fits (z+d.k)) (ret : Q (z+d.k)) :
    VerifiedMain p Q (fun _ => False) := by
  intro γ
  have empty : initialWorld γ (initial p) = world γ {} := by rw [d.entry defn]; rfl
  rw [empty]
  refine many_via d defn nfit kfit (fun s => iprop(world γ {} ⊢ wp p s [] (results Q (fun _ => False))))
    (fun _ _ path tail => To.wp path tail)
    (fun _ _ _ _ _ _ orders => wp_call_orders orders) ?_
  intro order args gathered
  have setup := start_two (γ := γ) (many_x d) (many_count d) (by decide)
  exact setup.trans ((bupd_mono (count_call effect fits ret γ order args gathered)).trans wp_update)

end Theseus.Logic
