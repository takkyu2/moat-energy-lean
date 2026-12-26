module

public import Moat.AscentLimit
public import Moat.LeadingSpec

/-! # Sharp leading coefficient on the upper side
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Tube

theorem estimate (hk : 1 < κ) :
    ∀ᶠ z : ℝ in atTop, ∀ {x}, Zone x z → ∀ u : Repulsion,
      reduced u (x^4) ≤ output κ z⁻¹*diluteScale (x^4) := by
  have hk' := zero_lt_one.trans hk
  have hr : 0 < 1/κ := by positivity
  have hr' : 1/κ < 1 := (div_lt_one hk').mpr hk
  obtain ⟨β,K,τ,M,C,q⟩ := cuts hr hr'
  have hI := retainI_pos hr
  have hc := coeff_pos q.axis (zero_lt_one.trans_le q.big) hI
  filter_upwards [q.frames,q.range,q.logarithm,
    size_le hk' q.axis hI hc,residue_le hk' q.axis hI hc,
    motion_le hk C hc,density_room hk,sum_bound hk] with z f p hl ha hj hg hm ho
  intro x s u
  obtain ⟨R,B,w⟩ := layout s
  let : NeZero B := ⟨w.bpos.ne'⟩
  have hx := s.pos
  have hz := s.zpos
  have ht : 0 ≤ tone κ x := by unfold tone; positivity
  have hp : 0 ≤ motion (root κ) x z := by
    have := root_pos hk'
    unfold motion
    positivity
  have h := f w (width x z) le_rfl s.width_le
  have h' := f w (broad x z) s.width_le le_rfl
  exact (Tube.trial u h h' (p w).1 q.mass q.part (hl s).1 (hl s).2
    (sub_pos.mpr hk) (one_le_pow₀ hk.le) ht (thickness s hk')
    (p w).2 w.ramp w.run (ha s) (size_pos s).le (hj s) (residue_pos s).le
    (hg s) hp (by positivity) s.small (hm w).1 (hm w).2 (fee_pos hk)).trans (ho w)

theorem dilute (hd : 1/phaseI < d) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ u : Repulsion, reduced u n < d*diluteScale n := by
  obtain ⟨κ,hk,hq⟩ := slack hd
  refine transfer ?_
  filter_upwards [estimate hk,(output_limit (zero_lt_one.trans hk)).eventually_lt_const hq]
    with z he ha
  intro x s u
  have hx := s.pos
  have hz := s.zpos
  exact (he s u).trans_lt (mul_lt_mul_of_pos_right ha (by rw [s.price]; positivity))

end Ascent

theorem sharp_upper : Spec.LeadingUpper := by
  intro d hd
  filter_upwards [Ascent.dilute hd] with n h
  intro γ hγ u
  exact mul_lt_mul_of_pos_left (h u) hγ

end Moat
