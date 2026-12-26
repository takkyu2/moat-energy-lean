module

public import Moat.CanopyUpper
public import Moat.CanopyTangent

/-! # The upper half of MK1, uniform in the energy units
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
theorem sharp_additive_upper (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ →
      additiveCoeff γ u n ≤ constantTerm u+ε := by
  filter_upwards [Dilute.small,Canopy.estimate u hε] with n hn he
  intro γ hγ
  have hp : 0 < E₁ n := div_pos (base_pos hn.1 hn.2.2) (twice_pos hn.2.2)
  rw [additiveCoeff,energy,mul_div_cancel_left₀ _ hγ.ne',div_le_iff₀ hp]
  exact sub_le_iff_le_add'.mpr he

theorem sharp_residual_floor (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → Bstar u - ε ≤ residual γ u n := by
  have hi := phaseI_pos
  filter_upwards [Dilute.small,sharp_additive_upper u
    (show 0 < ε/(2*𝑰) by positivity)] with n hn he
  intro γ hγ
  refine le_trans ?_ (Canopy.tangent hγ u hn.1 hn.2.1 hn.2.2)
  refine le_trans ?_ (mul_le_mul_of_nonpos_left (he γ hγ) (by
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hi.le))
  rw [constant_eq]
  exact le_of_eq (by field_simp;ring)

end Moat
