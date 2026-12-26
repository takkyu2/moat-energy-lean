module

public import Moat.AscentSpeed

/-! # Returning to the density variable with a fixed coefficient slack
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

def fee (κ : ℝ) := 9/(κ-1)

def output (κ y : ℝ) :=
  κ * multiplier (root κ) y + (9+fee κ) * contactCost κ * y^2

theorem fee_pos (hk : 1 < κ) : 0 < fee κ := div_pos (by norm_num) (sub_pos.mpr hk)

theorem fee_eq (hk : 1 < κ) : 1+9/fee κ = κ := by
  have := sub_pos.mpr hk
  unfold fee
  field_simp
  ring

theorem at_zero (hk : 0 < κ) : output κ 0 = κ^16/phaseI := by
  simp only [output,multiplier,zero_pow (by decide : (10:ℕ) ≠ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,add_zero,one_mul,root_sq hk]
  ring

theorem output_limit (hk : 0 < κ) :
    Tendsto (fun z : ℝ => output κ z⁻¹) atTop (𝓝 (κ^16/phaseI)) := by
  rw [← at_zero hk]
  have h : ContinuousAt (output κ) 0 := by unfold output multiplier; fun_prop
  exact h.tendsto.comp tendsto_inv_atTop_zero

theorem slack (hd : 1/phaseI < d) : ∃ κ : ℝ, 1 < κ ∧ κ^16/phaseI < d := by
  have h : Tendsto (fun k : ℝ => k^16/phaseI) (𝓝[>] 1) (𝓝 (1/phaseI)) := by
    have hc : ContinuousAt (fun k : ℝ => k^16/phaseI) 1 := by fun_prop
    simpa using hc.continuousWithinAt (s:=Set.Ioi 1) |>.tendsto
  have h₁ : ∀ᶠ k in 𝓝[>] (1:ℝ), 1 < k := self_mem_nhdsWithin
  exact (h₁.and (h.eventually_lt_const hd)).exists

theorem sum_bound (hk : 1 < κ) :
    ∀ᶠ z : ℝ in atTop, ∀ {x R B}, Layout x z R B →
      (1+9/fee κ)*Duet.cost R B (size x z) (motion (root κ) x z) +
      (9+fee κ)*Duet.loss R B (tone κ x) (size x z) (residue x z) ≤
      output κ z⁻¹*diluteScale (x^4) := by
  have hk' := zero_lt_one.trans hk
  have hv := fee_pos hk
  filter_upwards [eventually_ge_atTop (3200000:ℝ),eventually_ge_atTop (25600000*κ^2)]
    with z h hh
  intro x R B s
  have hx := s.pos
  have hz := s.zpos
  rw [fee_eq hk,s.price]
  refine (add_le_add (mul_le_mul_of_nonneg_left (s.window (root_pos hk') h) hk'.le)
    (mul_le_mul_of_nonneg_left (s.loss_bound hk' h hh) (by positivity : 0 ≤ 9+fee κ))).trans_eq ?_
  unfold output residue
  ring

end Ascent
end Moat
