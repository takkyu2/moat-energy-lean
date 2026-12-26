module

public import Moat.AxialPort

/-! # Sampling a narrow packet through an arbitrary complex linear map
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sample (hc : ∀ k l, weightFn Z k ≠ 0 → g l ≠ 0 → k+l ∈ Y)
    (x : Site L) (U : (Site L → ℂ) →ₗ[ℂ] E) :
    window Z x x * ‖U (packet g x)‖^2 ≤
      frac Y * ∑ y, window Z y x * ‖U (packet g y)‖^2 := by
  have he : ∑ y, Moat.kernel Y x y • (packet (weightFn Z) y x • U (packet g y)) =
      packet (weightFn Z) x x • U (packet g x) := by
    simp_rw [←U.map_smul,←map_sum]
    congr 1
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact reproduce hc x x v
  simp only [window,mul_assoc,←mul_sum]
  rw [mul_left_comm (frac _)]
  refine mul_le_mul_of_nonneg_left ?_ (volume_pos L).le
  rw [←mul_pow,←norm_smul,←he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  simp_rw [mul_pow]
  exact congrArg (· * ∑ y, ‖packet (weightFn Z) y x‖^2 * ‖U (packet g y)‖^2) (kernel_weight Y x)

def extent (b : ℝ) := 2*(14+b)
def fee (b : ℝ) := 36864*(extent b)^2
def support (L : ℕ) [NeZero L] (i : Site L) (r : ℝ) := (disk L r).image (· + i)

theorem fits (h : Frame r Z) (hg : ∀ k, g k ≠ 0 → gap k i ≤ b*r)
    (k l : Site L) (hk : weightFn Z k ≠ 0) (hl : g l ≠ 0) :
    k+l ∈ support L i (extent b*r) := by
  refine mem_image.mpr ⟨k+l-i,mem_filter.mpr ⟨mem_univ _,?_⟩,sub_add_cancel ..⟩
  have he := gap_shift k 0 l
  have hd := gap_shift (k+l) i (-i)
  rw [zero_add] at he
  rw [add_neg_cancel,←sub_eq_add_neg] at hd
  unfold extent
  linarith only [he,hd,within h hk,hg _ hl,gap_tri (k+l) l i]

theorem focus (h : Frame r (pieces L r)) (hb : 0 ≤ b) (hd : extent b*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hg : ∀ k, g k ≠ 0 → gap k i ≤ b*r) (x : Site L)
    (U : (Site L → ℂ) →ₗ[ℂ] E) :
    ‖U (packet g x)‖^2 ≤ fee b * ∑ y, window (pieces L r) y x * ‖U (packet g y)‖^2 := by
  have hr := h.1
  have hy : 1 ≤ extent b := by unfold extent; linarith
  have hc := disk_card (mul_pos (by linarith : 0 < extent b) hr) hd
    (hl.trans (by rw [mul_assoc];exact le_mul_of_one_le_left (by positivity) hy))
  have hf : frac (support L i (extent b*r)) ≤ peak (pieces L r)*fee b := by
    refine le_trans (b:=36*(extent b*r)^2) ?_ ?_
    · rw [frac,div_le_iff₀ (volume_pos _)]
      exact (Nat.cast_le.mpr card_image_le).trans hc
    · unfold fee
      linarith only [mul_le_mul_of_nonneg_right (coarse h) (sq_nonneg (extent b))]
  apply le_of_mul_le_mul_left _ ((frac_pos h.pos).trans_le (peak_ge h))
  have he := sample (fits h hg) x U
  rw [diagonal h] at he
  rw [←mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right hf (sum_nonneg fun y _ =>
    mul_nonneg ((kernel h).pos _ _) (sq_nonneg _)))

end Axial
end Moat
