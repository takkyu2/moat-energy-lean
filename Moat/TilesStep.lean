module

public import Moat.Tiles

/-! # Exact interpolation and normalized cell sums on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid Atlas Shear
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {L : ℕ} [NeZero L] {P K : Site L}
local notation "𝑽" => Moat.volume L

def paint (f : Site L → ℝ) (k : Momentum) :=
  ∑ i, (tile i).indicator (fun _ => f i) k

theorem paint_value (f : Site L → ℝ) (hk : k ∈ tile K) : paint f k = f K := by
  rw [paint,sum_eq_single_of_mem K (mem_univ K),Set.indicator_of_mem hk]
  intro i _ hi
  exact Set.indicator_of_notMem (fun h => hi (tile_unique h hk)) _

theorem indicator_test (f : Site L → ℝ) (i : Site L) :
    IntegrableOn ((tile i).indicator (fun _ => f i)) zone :=
  ((integrable_indicator_iff (tile_measurable _)).mpr
    (integrableOn_const (lt_of_le_of_lt (measure_mono (tile_zone i))
      zone_compact.measure_lt_top).ne)).integrableOn

theorem paint_integrable (f : Site L → ℝ) : IntegrableOn (paint f) zone :=
  integrable_finsetSum univ fun i _ => indicator_test f i

theorem paint_sum (f : Site L → ℝ) :
    (∫ k in zone, paint f k) = step L ^ 2 * ∑ i, f i := by
  unfold paint
  rw [integral_finsetSum univ (fun i _ => indicator_test f i),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [setIntegral_indicator (tile_measurable i),Set.inter_eq_self_of_subset_right (tile_zone i),
    setIntegral_const,smul_eq_mul,tile_area]

theorem average (f : Site L → ℝ) :
    (∫ k in zone, paint f k)/(2*π)^2 = (∑ i, f i)/𝑽 := by
  rw [paint_sum,step,Moat.volume]
  have h : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  field_simp

theorem compare {f : Site L → ℝ} {g H : Momentum → ℝ}
    (hg : IntegrableOn g zone) (hh : IntegrableOn H zone)
    (he : ∀ i k, k ∈ tile i → |f i - g k| ≤ H k) :
    |(∑ i, f i)/𝑽 - (∫ k in zone, g k)/(2*π)^2| ≤ (∫ k in zone, H k)/(2*π)^2 := by
  rw [←average,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (2*π)^2),
    ←integral_sub (paint_integrable f) hg,←Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hh ?_) (sq_nonneg _)
  filter_upwards [cover L] with k hk
  obtain ⟨i,hi⟩ := hk
  rw [paint_value f hi,Real.norm_eq_abs]
  exact he i k hi

theorem relative {f : Site L → ℝ} {g : Momentum → ℝ} (hg : IntegrableOn g zone)
    (he : ∀ i k, k ∈ tile i → |f i - g k| ≤ a*g k) :
    |(∑ i, f i)/𝑽 - (∫ k in zone, g k)/(2*π)^2| ≤ a*((∫ k in zone, g k)/(2*π)^2) := by
  rw [←mul_div_assoc,←integral_const_mul]
  exact compare hg (hg.const_mul a) he

end Tiles
end Moat
