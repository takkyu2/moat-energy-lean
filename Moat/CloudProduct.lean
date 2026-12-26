module

public import Moat.CloudMass

/-! # Reproducing products in a larger frequency disk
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


def Covers (Y Z : Finset (Site L)) :=
  ∀ k ∈ Z, ∀ l ∈ Z, k+l ∈ Y

theorem covers (hr : 0 < r) (hs : Z ⊆ disk L r) : Covers (thick L r) Z := by
  intro k hk l hl
  have he : gap (k+l) k ≤ 2*gap l 0 := by
    simpa only [zero_add,add_comm l] using gap_shift l 0 k
  exact mem_filter.mpr ⟨mem_univ _,by
    linarith only [he,gap_tri (k+l) k 0,(mem_filter.mp (hs hk)).2,(mem_filter.mp (hs hl)).2,hr]⟩

theorem kernel_plane (hk : k ∈ Y) (x : Site L) :
    ∑ u, kernel Y x u * plane k u = plane k x := by
  simp only [kernel,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,mul_comm (conj (plane _ _)),plane_orth']
  simp [hk]

theorem pair_kernel (hk : k+l ∈ Y) (x y z : Site L) :
    ∑ u, kernel Y x u * (outer k u y * outer l u z) = outer k x y * outer l x z := by
  have he (u : Site L) :
      outer k u y * outer l u z =
        plane (k+l) u * (conj (plane k y)*conj (plane l z)/(L:ℂ)) := by
    rw [outer,outer,mul_mul_mul_comm,product_plane]
    ring
  simp_rw [he,←mul_assoc,←sum_mul,kernel_plane hk]

theorem reproduce (hc : Covers Y Z) (x y z : Site L) :
    ∑ u, kernel Y x u * (kernel Z u y * kernel Z u z) = kernel Z x y * kernel Z x z := by
  have he (u : Site L) :
      kernel Z u y * kernel Z u z = ∑ k ∈ Z, ∑ l ∈ Z, outer k u y * outer l u z := by
    rw [kernel,kernel,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum ..
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l hl => pair_kernel (hc k hk l hl) _ _ _

theorem brick_reproduce (hc : Covers Y Z) (x y z : Site L) :
    ∑ u, kernel Y x u * (brick Z u y * brick Z u z) = brick Z x y * brick Z x z := by
  have he (u : Site L) : brick Z u y * brick Z u z =
      ((frac Z:ℂ)⁻¹)^2 * (kernel Z u y * kernel Z u z) := by
    rw [brick_eq,brick_eq,mul_mul_mul_comm,sq]
  simp_rw [he,mul_left_comm (kernel Y x _) (((frac Z:ℂ)⁻¹)^2),←mul_sum,reproduce hc]

theorem reproduce_sq (hc : Covers Y Z) (x y z : Site L) :
    ‖brick Z x y‖^2 * ‖brick Z x z‖^2 ≤
      frac Y * ∑ u, ‖brick Z u y‖^2 * ‖brick Z u z‖^2 := by
  rw [←mul_pow,←norm_mul,←brick_reproduce hc]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  simp_rw [mul_pow]
  exact congrArg (· * ∑ u, ‖brick Z u y‖^2 * ‖brick Z u z‖^2) (kernel_weight Y x)

theorem local_product (hc : Covers Y Z) (x y z : Site L) :
    A Z x y * A Z x z ≤ frac Y * M Z y z := by
  have he (u : Site L) : A Z u y * A Z u z =
      (frac Z)^2 * (‖brick Z u y‖^2 * ‖brick Z u z‖^2) := by
    rw [A,A,mul_mul_mul_comm,sq (frac Z)]
  rw [he,M]
  simp_rw [he,←mul_sum]
  rw [mul_left_comm (frac Y)]
  exact mul_le_mul_of_nonneg_left (reproduce_sq hc ..) (sq_nonneg _)

end Cloud
end Moat
