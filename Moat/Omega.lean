module

public import Moat.Radial

/-! # Order and comparison for the arc integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Contour

open MeasureTheory

/-- Only points of open arcs occur in these integrals. -/
def OnArcs (P : Momentum → Prop) : Prop :=
  ∀ (e : Arc) z, z ∈ Set.Ioo (0:ℝ) 1 → P (arc e z)

theorem cost_inside : OnArcs (fun q => 0 < cost q) :=
  fun e _ hz => cost_pos e (Set.Ioo_subset_Ioc_self hz)

variable {F G : Momentum → ℝ}

theorem ArcIntegrable.dom (hg : ArcIntegrable G) (hm : Measurable F)
    (h : OnArcs (fun q => |F q| ≤ G q)) : ArcIntegrable F := by
  intro e
  have hd : AEStronglyMeasurable density
      (MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1)) :=
    (continuous_density.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' (hg e) (hd.mul
    (hm.comp (continuous_arc e).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos hz)]
  exact mul_le_mul_of_nonneg_left (h e z hz) (density_pos hz).le

theorem omega_mono (hf : ArcIntegrable F) (hg : ArcIntegrable G)
    (h : OnArcs (fun q => F q ≤ G q)) : omega F ≤ omega G := by
  refine sum_le_sum fun e _ => setIntegral_mono_on (hf e) (hg e) measurableSet_Ioo ?_
  intro z hz
  exact mul_le_mul_of_nonneg_left (h e z hz) (density_pos hz).le

theorem omega_nonneg (h : OnArcs (fun q => 0 ≤ F q)) : 0 ≤ omega F := by
  refine sum_nonneg fun e _ => setIntegral_nonneg measurableSet_Ioo ?_
  intro z hz
  exact mul_nonneg (density_pos hz).le (h e z hz)

theorem omega_pos (hf : ArcIntegrable F)
    (h : OnArcs (fun q => 0 < F q)) : 0 < omega F := by
  refine sum_pos (fun e _ => ?_) univ_nonempty
  have hp z (hz : z ∈ Set.Ioo (0:ℝ) 1) : 0 < density z * F (arc e z) :=
    mul_pos (density_pos hz) (h e z hz)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hf e)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (hp z hz).le
  · rw [Set.inter_eq_self_of_subset_right (fun z hz => (hp z hz).ne')]
    exact isOpen_Ioo.measure_pos _ ⟨1/2,by norm_num⟩

theorem one_integrable : ArcIntegrable (fun _ => 1) := by
  intro e
  simp only [mul_one]
  exact continuous_density.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem mass_pos : 0 < omega (fun _ => 1) := omega_pos one_integrable (fun _ _ _ => zero_lt_one)

theorem const_integrable (c : ℝ) : ArcIntegrable (fun _ => c) := by
  simpa using one_integrable.const_mul c

theorem omega_const (c : ℝ) : omega (fun _ => c) = c * omega (fun _ => 1) := by
  simpa using omega_const_mul c (fun _ => 1)

end Contour
end Moat
