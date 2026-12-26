module

public import Moat.AzaleaCombine
public import Moat.VerbenaPlain
public import Moat.GinkgoProp

/-! # Appending the two orientation blocks in the four-leg channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Marigold

open Moat.Mirror Moat.Verbena
open Moat.Azalea (append)
variable {L : ℕ} [NeZero L] {I J K X E : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d B C D a r σ e b : ℝ} {n : ℕ}
    {A : Symbol L J} {F : Symbol L K}
local notation "𝑽" => volume L


local notation "𝑲" => Site L

theorem build_append (A : Symbol L J) (F : Symbol L K) (U : Input L J E) (T : Input L K E) :
    build (append A F) (append U T) = build A U + build F T := by
  funext x
  simp only [build,Pi.add_apply,Fintype.sum_sum_type,append,Sum.elim_inl,Sum.elim_inr]

omit [NeZero L] in
theorem add_bulk (σ : ℝ) (U T : 𝑲 → 𝑲 → 𝑲 → E) :
    bulk (Ginkgo.coeff σ (Ginkgo.send (fun _ _ => 1) U)) +
      bulk (Ginkgo.coeff σ (Ginkgo.send (fun _ _ => 1) T)) =
      bulk (Ginkgo.coeff σ (Ginkgo.send (fun _ _ => 1) (U+T))) := by
  funext x
  simp only [bulk,Ginkgo.coeff,Ginkgo.orbit,Ginkgo.turns,Ginkgo.inside,Ginkgo.send,
    Pi.add_apply,smul_add]
  abel

variable [Fintype X]
theorem triple_append (d : ℝ) (H : 𝑲 → X → ℂ)
    (U : Input L J (Wave X)) (T : Input L K (Wave X)) :
    triple d H (append U T) = triple d H U + triple d H T := by
  simp only [triple,append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]

end Marigold
end Moat
