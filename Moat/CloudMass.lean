module

public import Moat.CloudSpectral

/-! # A normalized spatial envelope for each width in momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


def frac (Z : Finset (Site L)) := (Z.card:ℝ)/volume L

def A (Z : Finset (Site L)) (x y : Site L) := frac Z * ‖brick Z x y‖^2

def M (Z : Finset (Site L)) (y z : Site L) := ∑ u, A Z u y * A Z u z

theorem frac_pos (hz : 0 < (Z.card:ℝ)) : 0 < frac Z :=
  div_pos hz (volume_pos L)

theorem kernel_max (Z : Finset (Site L)) (x y : Site L) : ‖kernel Z x y‖ ≤ frac Z := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_conj,plane_norm,sum_const,nsmul_eq_mul,
    frac,volume,div_eq_mul_inv,sq,mul_inv_rev,le_refl]

theorem brick_eq (Z : Finset (Site L)) (x y : Site L) :
    brick Z x y = ((frac Z:ℂ))⁻¹ * kernel Z x y := by
  simp [brick,frac,div_eq_mul_inv,mul_comm]

theorem brick_norm (Z : Finset (Site L)) (x y : Site L) :
    ‖brick Z x y‖ = ‖kernel Z x y‖ / frac Z := by
  rw [brick_eq,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ frac Z by unfold frac;have := volume_pos L;positivity),
    div_eq_inv_mul]

theorem brick_le (hz : 0 < (Z.card:ℝ)) (x y : Site L) : ‖brick Z x y‖ ≤ 1 := by
  rw [brick_norm]
  exact (div_le_one (frac_pos hz)).mpr (kernel_max ..)

theorem A_nonneg (Z : Finset (Site L)) (x y : Site L) : 0 ≤ A Z x y := by
  have := volume_pos L
  unfold A frac
  positivity

theorem A_swap (Z : Finset (Site L)) (x y : Site L) : A Z x y = A Z y x := by
  rw [A,A,brick_norm,brick_norm,kernel_swap]

theorem A_sum (hz : 0 < (Z.card:ℝ)) (x : Site L) : ∑ y, A Z x y = 1 := by
  have hh := frac_pos hz
  simp only [A,brick_norm,div_pow,←mul_sum,←sum_div]
  change frac Z * (weight (kernel Z x)/(frac Z)^2) = _
  rw [kernel_weight]
  change frac Z*(frac Z/(frac Z)^2) = _
  field_simp

theorem M_nonneg (Z : Finset (Site L)) (y z : Site L) : 0 ≤ M Z y z :=
  sum_nonneg fun _ _ => mul_nonneg (A_nonneg ..) (A_nonneg ..)

theorem M_sum (hz : 0 < (Z.card:ℝ)) (y : Site L) : ∑ z, M Z y z = 1 := by
  unfold M
  rw [sum_comm]
  simp_rw [←mul_sum,A_sum hz,mul_one,A_swap Z _ y]
  exact A_sum hz y

theorem K_real (hZ : Reflects Z) (hY : Reflects Y) (x y : Site L) :
    (K Z Y x y:ℂ) = packet (plateau Z Y) x y := by
  rw [kernel_formula hZ hY,plateau,soften_packet,base_eq]

theorem K_le (hZ : Reflects Z) (hY : Reflects Y) (x y : Site L) :
    |K Z Y x y| ≤ frac Y * ‖brick Z x y‖^4 := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,kernel_formula hZ hY,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (kernel_max ..) (by positivity)

theorem K_bound (hZ : Reflects Z) (hY : Reflects Y) (hz : 0 < (Z.card:ℝ))
    (hc : frac Y ≤ a * frac Z) (x y : Site L) :
    |K Z Y x y| ≤ a * A Z x y := by
  refine (K_le hZ hY x y).trans ?_
  rw [A,←mul_assoc]
  exact mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg _) (brick_le hz x y) (by decide))
    (by positivity) ((by unfold frac;have := volume_pos L;positivity : 0 ≤ frac Y).trans hc)

theorem K_sum (hZ : Reflects Z) (hY : Reflects Y) (hz : 0 < (Z.card:ℝ))
    (hc : frac Y ≤ a * frac Z) (x : Site L) : ∑ y, |K Z Y x y| ≤ a := by
  refine (sum_le_sum fun y _ => K_bound hZ hY hz hc x y).trans_eq ?_
  rw [←mul_sum,A_sum hz,mul_one]

theorem K_swap (Z Y : Finset (Site L)) (x y : Site L) : K Z Y x y = K Z Y y x := by
  unfold K
  have he : conj (packet (plateau Z Y) x y) = packet (plateau Z Y) y x := by
    simp only [packet,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [←he,Complex.conj_re]

theorem M_swap (Z : Finset (Site L)) (x y : Site L) : M Z x y = M Z y x :=
  sum_congr rfl fun _ _ => mul_comm ..

end Cloud
end Moat
