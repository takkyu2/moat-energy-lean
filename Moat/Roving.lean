module

public import Moat.BeaconRoute

/-! # Sampling an outgoing narrow mode at a second point
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Roving
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
theorem window_eq (hz : Frame r Z) (x y : Site L) :
    Axial.window Z x y = peak Z*(‖brick Z x y‖^4)^2 := by
  have he : ‖Moat.kernel Z x y‖ = ‖brick Z x y‖*frac Z := by
    rw [brick_norm,div_mul_cancel₀ _ (frac_pos hz.pos).ne']
  rw [Axial.window,peak,Axial.factor,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (√(normSq Z))⁻¹),norm_pow,he]
  ring

variable {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]

theorem sample (hc : ∀ k l, weightFn Z k ≠ 0 → g l ≠ 0 → k+l ∈ Y)
    (x y : Site L) (U : (Site L → ℂ) →ₗ[ℂ] E₀) :
    Axial.window Z x y * ‖U (packet g x)‖^2 ≤
      frac Y * ∑ z, Axial.window Z z y * ‖U (packet g z)‖^2 := by
  have he : ∑ z, Moat.kernel Y x z • (packet (weightFn Z) z y • U (packet g z)) =
      packet (weightFn Z) x y • U (packet g x) := by
    simp_rw [←U.map_smul,←map_sum]
    congr 1
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Axial.reproduce hc x y v
  simp only [Axial.window,mul_assoc,←mul_sum]
  rw [mul_left_comm (frac _)]
  refine mul_le_mul_of_nonneg_left ?_ (volume_pos L).le
  rw [←mul_pow,←norm_smul,←he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  simp_rw [mul_pow]
  exact congrArg (· * ∑ z, ‖packet (weightFn Z) z y‖^2 * ‖U (packet g z)‖^2)
    (kernel_weight Y x)

theorem price (h : Frame r (pieces L r)) (hd : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (i : Site L) :
    frac (Axial.support L i (extent 1*r)) ≤ peak (pieces L r)*Axial.fee 1 := by
  have hr := h.1
  have hy : 1 ≤ extent 1 := by norm_num [extent]
  have hc := disk_card (mul_pos (by linarith : 0 < extent 1) hr) hd
    (hl.trans (by rw [mul_assoc];exact le_mul_of_one_le_left (by positivity) hy))
  refine le_trans (b:=36*(extent 1*r)^2) ?_ ?_
  · rw [frac,div_le_iff₀ (volume_pos _)]
    exact (Nat.cast_le.mpr card_image_le).trans hc
  unfold Axial.fee
  linarith only [mul_le_mul_of_nonneg_right (coarse h) (sq_nonneg (extent 1))]

theorem focus (h : Frame r (pieces L r)) (hd : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hg : ∀ k, g k ≠ 0 → gap k p ≤ r) (x y : Site L)
    (U : (Site L → ℂ) →ₗ[ℂ] E₀) :
    (‖brick (pieces L r) x y‖^4)^2 * ‖U (packet g x)‖^2 ≤
      Axial.fee 1 * ∑ i, ‖U (packet (Axial.block (pieces L r) g i) y)‖^2 := by
  apply le_of_mul_le_mul_left _ ((frac_pos h.pos).trans_le (peak_ge h))
  have he := sample (Axial.fits h (b:=1) (i:=p) (g:=g) (by simpa using hg)) x y U
  rw [←mul_assoc,←window_eq h,once,←mul_assoc]
  simp_rw [(Axial.kernel h).sym y]
  exact he.trans (mul_le_mul_of_nonneg_right (price h hd hl p)
    (sum_nonneg fun z _ => mul_nonneg ((Axial.kernel h).pos _ _) (sq_nonneg _)))

end Roving
end Moat
