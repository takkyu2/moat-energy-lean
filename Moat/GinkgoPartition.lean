module

public import Moat.GinkgoProp

/-! # Taking out the kinetic leg without a loss of symmetry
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

theorem exact_weight (hσ : 0 < σ)
    (hB : ∀ k u l v, B k u l v ≠ 0 → σ^2 ≤ square k u l v)
    (hG : ∀ k u l v, G u l v k = G k u l v)
    (hG' : ∀ k u l v, G k l v u = G k u l v) :
    (L:ℝ)*𝑽 * pairing (coeff σ B) (fun k u l v => (g (momentum k):ℂ) • G k u l v) =
      pairing B G := by
  let H := fun k u l v => prop σ k u l v * (⟪orbit B k u l v,G k u l v⟫_ℂ).re
  have hr (k u l v : 𝑲) : H u l v k = H k u l v := by
    unfold H
    rw [prop_cycle,orbit_cycle,hG]
  have hv := volume_pos L
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have he : 3*((L:ℝ)*𝑽 * pairing (coeff σ B) (fun k u l v => (g (momentum k):ℂ) • G k u l v)) =
      total (fun k u l v => height k^2*H k u l v) := by
    simp only [pairing,total,mul_sum,coeff,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_ofReal_mul,height,sq_abs,H]
    refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun v _ => ?_
    field_simp
  have hs : total (fun k u l v => square k u l v*H k u l v) = pairing (orbit B) G := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun v _ => ?_
    dsimp only [H]
    by_cases hc : σ^2 ≤ square k u l v
    · rw [←mul_assoc,prop,max_eq_right hc,mul_inv_cancel₀ ((sq_pos_of_pos hσ).trans_le hc).ne',one_mul]
    simp [narrow hB hc]
  linarith only [he,distribute hr,hs,orbit_pair hG hG' B]

end Ginkgo
end Moat
