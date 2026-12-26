module

public import Moat.OffsetProfile

/-! # Uniform support margins for a fixed smooth four-body profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.LZ Moat.Transfer
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ} {P Q : Transfer.Point}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

def margin (P : Transfer.Point) :=
  min |P.1.1| (min |P.1.2| (min |sin P.2.1.1| (min |sin P.2.1.2| |P.2.2|)))

theorem positive (hp : P ∈ Transfer.domain) : 0 < margin P :=
  lt_min (abs_pos.mpr hp.1.1) (lt_min (abs_pos.mpr hp.1.2)
    (lt_min (abs_pos.mpr hp.2.1) (lt_min (abs_pos.mpr hp.2.2.1) (abs_pos.mpr hp.2.2.2.1))))

structure Tame (C : ℝ) (β : Transfer.Point → ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ P, |β P| ≤ C
  change : ∀ P Q, |β P-β Q| ≤ C*‖P-Q‖
  support : ∀ P, β P ≠ 0 → ‖P‖ ≤ C
  separated : ∀ P, β P ≠ 0 → 1/C ≤ margin P
  symm : ∀ P, β (Transfer.flip P) = β P

theorem tame (h : Transfer.Admissible β) : ∃ C, Tame C β := by
  obtain ⟨u,hu⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
  obtain ⟨b,hb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.2.1 h.1 (by simp)
  have hc : IsCompact (tsupport β) := h.2.1
  obtain ⟨c,hc'⟩ := hc.bddAbove_image continuous_norm.continuousOn
  have hg : Continuous margin := by unfold margin;fun_prop
  have hm : ContinuousOn (fun P => 1/margin P) (tsupport β) :=
    continuousOn_const.div hg.continuousOn (fun _ hP => (positive (h.2.2.1 hP)).ne')
  obtain ⟨r,hr⟩ := hc.bddAbove_image hm
  let C := max (max 1 u) (max (b : ℝ) (max c r))
  have hC : 1 ≤ C ∧ u ≤ C ∧ (b : ℝ) ≤ C ∧ c ≤ C ∧ r ≤ C := by
    unfold C; simp only [le_max_iff]; grind
  refine ⟨C,hC.1,fun P => ?_,fun P Q => ?_,fun P hp => ?_,fun P hp => ?_,h.2.2.2⟩
  · rw [←Real.norm_eq_abs]
    exact (hu P).trans hC.2.1
  · rw [←Real.norm_eq_abs,←dist_eq_norm,←dist_eq_norm]
    exact (hb.dist_le_mul P Q).trans (mul_le_mul_of_nonneg_right hC.2.2.1 dist_nonneg)
  · exact (hc' (Set.mem_image_of_mem _ (subset_tsupport β hp))).trans hC.2.2.2.1
  have ht : P ∈ tsupport β := subset_tsupport β hp
  rw [div_le_iff₀ (zero_lt_one.trans_le hC.1),mul_comm]
  exact (div_le_iff₀ (positive (h.2.2.1 ht))).mp
    ((hr (Set.mem_image_of_mem _ ht)).trans hC.2.2.2.2)

namespace Tame

theorem pos (h : Tame C β) : 0 < C := zero_lt_one.trans_le h.one

theorem mono (h : Tame C β) (hc : C ≤ H) : Tame H β where
  one := h.one.trans hc
  bound P := (h.bound P).trans hc
  change P Q := (h.change P Q).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  support P hp := (h.support P hp).trans hc
  separated P hp := (one_div_le_one_div_of_le h.pos hc).trans (h.separated P hp)
  symm := h.symm

theorem apart (h : Tame C β) (hp : β (v,q,t) ≠ 0) :
    (1/C ≤ |v.1| ∧ 1/C ≤ |v.2|) ∧ (1/C ≤ |sin q.1| ∧ 1/C ≤ |sin q.2|) ∧
      1/C ≤ |t| ∧ 1/C ≤ |moved v q t| := by
  have hf : β (Transfer.flip (v,q,t)) ≠ 0 := by rwa [h.symm]
  have h₁ := h.separated _ hp
  have h₂ := h.separated _ hf
  simp only [margin,Transfer.flip,le_min_iff] at h₁ h₂
  exact ⟨⟨h₁.1,h₁.2.1⟩,⟨h₁.2.2.1,h₁.2.2.2.1⟩,h₁.2.2.2.2,h₂.2.2.2.2⟩

theorem size (h : Tame C β) (hp : β (v,q,t) ≠ 0) :
    ‖v‖ ≤ C ∧ ‖q‖ ≤ C ∧ |t| ≤ C := by
  simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using h.support _ hp

end Tame

end Dill
end Moat
