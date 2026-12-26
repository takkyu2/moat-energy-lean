module

public import Moat.ShearAngle
public import Moat.ProfileDomain
public import Moat.StripMeasure

/-! # Rectangular momentum quadrature on an arbitrary parity torus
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

def land (K : Site L) : Momentum := (actual K.1,actual K.2)
def tile (K : Site L) := cell K.1 ×ˢ cell K.2

theorem land_mem (K : Site L) : land K ∈ zone :=
  ⟨abs_le.mp (actual_max _),abs_le.mp (actual_max _)⟩

theorem cell_mem {i : ZMod L} {y : ℝ} (hy : y ∈ cell i) :
    y ∈ Set.Icc (-π) π := by
  have hh : ((i+Atlas.center L).val:ℝ)+1 ≤ L := by exact_mod_cast (i+Atlas.center L).val_lt
  have h := mul_le_mul_of_nonneg_left hh (step_pos L).le
  rw [Atlas.width,mul_add,mul_one] at h
  have hp := mul_nonneg (step_pos L).le (Nat.cast_nonneg (α := ℝ) (i+Atlas.center L).val)
  simp only [cell,node,Set.mem_Ico] at hy
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem tile_zone (K : Site L) : tile K ⊆ zone := fun _ h => ⟨cell_mem h.1,cell_mem h.2⟩

omit [NeZero L] in
theorem tile_measurable (K : Site L) : MeasurableSet (tile K) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem drift_bound {i : ZMod L} {y : ℝ} (hy : y ∈ cell i) : |actual i - y| ≤ 2*step L := by
  have hh := abs_le.mp (actual_close i)
  have hd := abs_le.mp (Shear.drift hy)
  rw [abs_le]; constructor <;> linarith

theorem land_close (h : k ∈ tile K) : ‖land K - k‖ ≤ 2*step L := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (drift_bound h.1) (drift_bound h.2)

theorem tile_unique (h : k ∈ tile K) (h' : k ∈ tile P) : K = P :=
  Prod.ext (cell_unique h.1 h'.1) (cell_unique h.2 h'.2)

theorem tile_area (K : Site L) : MeasureTheory.volume.real (tile K) = step L ^ 2 := by
  have hp := step_pos L
  rw [measureReal_def,tile,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ←measureReal_def,←measureReal_def,cell,cell,Real.volume_real_Ico,Real.volume_real_Ico]
  simp [max_eq_left hp.le,sq]

theorem cover (L : ℕ) [NeZero L] :
    ∀ᵐ k ∂(MeasureTheory.volume.restrict zone), ∃ K : Site L, k ∈ tile K := by
  have he : ∀ᵐ k : Momentum, k.1 ≠ π ∧ k.2 ≠ π := by
    have hm : IsOpen {k : Momentum | k.1 ≠ π ∧ k.2 ≠ π} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae hm.measurableSet).mpr
    filter_upwards [avoid π] with a ha
    filter_upwards [avoid π] with b hb
    exact ⟨ha,hb⟩
  filter_upwards [ae_restrict_mem zone_compact.measurableSet,ae_restrict_of_ae he] with k hk h
  obtain ⟨i,hi⟩ := Atlas.cover L (show k.1 ∈ Set.Ico (-π) π from
    ⟨hk.1.1,lt_of_le_of_ne hk.1.2 h.1⟩)
  obtain ⟨j,hj⟩ := Atlas.cover L (show k.2 ∈ Set.Ico (-π) π from
    ⟨hk.2.1,lt_of_le_of_ne hk.2.2 h.2⟩)
  exact ⟨(i,j),hi,hj⟩

end Tiles
end Moat
