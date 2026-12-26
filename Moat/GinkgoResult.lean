module

public import Moat.GinkgoRow

/-! # The four-leg charge on the physical momentum sums
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

variable {f g : Site L → ℝ}
variable {T : ℝ} {m : Site L → Site L → ℝ}
    {U : Site L → Site L → Site L → E}


def bill (a σ T : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) :=
  2/𝑽^2 * ∑ k, ∑ u, ∑ P, row a σ T P u * ‖U k u P‖^2

theorem result (ht : 0 < T) (ha : 0 ≤ a) (hσ : 0 < σ) (hm : ∀ l v, |m l v| ≤ 1)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hT : ∀ k, T < height k → f k = 0 ∧ g k = 0)
    (h : ∀ k u P, U k u P ≠ 0 → f k = 1 ∧ g u = 1 ∧ f u = 0) :
    weightedSum a σ (send m U) ≤ bill a σ T U := by
  have hh := price (B:=send m U) ha hσ hf hg hT (fun k u l v hn =>
    h k u (l+v) (fun he => hn (by simp [send,he])))
  have hv := volume_pos L
  apply le_of_mul_le_mul_left _ (pow_pos hv 3)
  refine hh.trans ((mul_le_mul_of_nonneg_left (budget ht ha hσ hm U) zero_le_two).trans_eq ?_)
  unfold bill
  field_simp

end Ginkgo
end Moat
