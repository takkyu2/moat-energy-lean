module

public import Moat.AxialFourier
public import Moat.SieveTest

/-! # Row increments of finite Fourier projectors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

theorem squared (W : Finset (Site L)) (x y : Site L) :
    ∑ u, ‖Moat.kernel W x u - Moat.kernel W y u‖^2 =
    ∑ k ∈ W, ‖plane k x - plane k y‖^2 := by
  have he (u) : Moat.kernel W x u - Moat.kernel W y u =
      conj (∑ k ∈ W, plane k u • conj (plane k x-plane k y)) := by
    simp only [Moat.kernel,map_sum,smul_eq_mul,map_mul,starRingEnd_self_apply,
      ←sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [he,Complex.norm_conj]
  rw [synth_finset W (fun k => conj (plane k x-plane k y))]
  simp only [Complex.norm_conj]

theorem wave (f : Site L → ℝ) (k x : Site L) :
    ∑ y, packet f x y • (plane k y-plane k x) =
      ((f k-f 0:ℝ):ℂ)*plane k x := by
  have h₁ (y : Site L) : plane (0 : Site L) y = (L:ℂ)⁻¹ := by
    simp [plane,phase]
  have h₂ := Screen.packet_plane f x 0
  simp only [h₁,←sum_mul] at h₂
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h₃ := mul_right_cancel₀ (inv_ne_zero hl) h₂
  simp only [smul_eq_mul,mul_sub,sum_sub_distrib,Screen.packet_plane,←sum_mul,h₃,
    Complex.ofReal_sub,sub_mul]

theorem packet_bound (hZ : 0 < (Z.card:ℝ)) (x y u : Site L) :
    frac Z * ‖packet (plateau Z Y) x u - packet (plateau Z Y) y u‖ ≤
    ‖Moat.kernel Z x u‖*‖Moat.kernel Y x u-Moat.kernel Y y u‖ +
    4*‖Moat.kernel Z x u-Moat.kernel Z y u‖*‖Moat.kernel Y y u‖ := by
  have hp := frac_pos hZ
  have hx := brick_le hZ x u
  have hy := brick_le hZ y u
  have h₁ : ‖brick Z x u ^ 4‖ ≤ ‖brick Z x u‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hx (by decide)
  have h₂ : ‖brick Z x u^4-brick Z y u^4‖ ≤ 4*‖brick Z x u-brick Z y u‖ := by
    have aux (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
        ‖a^2-b^2‖ ≤ 2*‖a-b‖ := by
      rw [sq_sub_sq,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le ..).trans (by linarith)) (norm_nonneg _)
    rw [show 4 = 2*2 by decide, pow_mul,pow_mul]
    have ht := aux (brick Z x u^2) (brick Z y u^2)
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hy)
    linarith only [ht,aux _ _ hx hy]
  have h₃ : frac Z*‖brick Z x u-brick Z y u‖ =
      ‖Moat.kernel Z x u - Moat.kernel Z y u‖ := by
    rw [brick_eq,brick_eq,←mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,mul_inv_cancel_left₀ hp.ne']
  have h₄ : frac Z*‖brick Z x u‖ = ‖Moat.kernel Z x u‖ := by
    rw [brick_norm,mul_div_cancel₀ _ hp.ne']
  rw [plateau,soften_packet,soften_packet,base_eq,base_eq,
    show ∀ a b c d : ℂ, a*b-c*d=a*(b-d)+(a-c)*d by intros;ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le).trans ?_
  rw [norm_mul,norm_mul,mul_add,←mul_assoc,←mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h₁ hp.le).trans_eq h₄) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₂ hp.le).trans_eq (by rw [mul_left_comm,h₃])) (norm_nonneg _)

end Maple
end Moat
