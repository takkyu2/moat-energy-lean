module

public import Moat.BalanceMain
public import Moat.BalanceMixed
public import Moat.TransferInf

/-! # Equivalence of the two variational formulas for the full coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

def off (d : Momentum → ℝ) := (∑ e, ∫ x, mixedChart d e x ∂fullMeasure) / (2*(2*π)^2)

def price (d : Momentum → ℝ) := massive + off d

theorem off_eq {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure) :
    off d = costFunctional d + adjustment := by
  rw [off,costFunctional,adjustment]
  simp_rw [mixed_integral hd]
  rw [sum_add_distrib,←mul_sum]
  ring

theorem price_eq {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure) :
    price d = B₁ + costFunctional d := by
  rw [price,off_eq hd,←massive_eq]
  ring

theorem value : price dStar = B :=
  price_eq (d := dStar) second_integrable

theorem gap {d : Momentum → ℝ} (hd : Profile d) :
    price d - B = (∫ D, K D * (d D - dStar D)^2) / (2*(2*π)^2) := by
  rw [price_eq hd.test,B,add_sub_add_left_eq_sub,LZ.gap hd.test]

theorem infimum :
    IsGLB {c : ℝ | ∃ d, Profile d ∧ price d = c} B := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rw [price_eq hd.test,B]
    exact add_le_add_right (minimum hd.test).2 _
  · intro c hc
    by_contra! h
    obtain ⟨d,hd,_,he⟩ := profile_inf (half_pos (sub_pos.mpr h))
    have hh : c ≤ price d := hc ⟨d,hd,rfl⟩
    rw [price_eq hd.test] at hh
    unfold B at *
    linarith

theorem both {ε : ℝ} (hε : 0 < ε) :
    ∃ d b, Profile d ∧ Transfer.Admissible b ∧
      B ≤ price d ∧ price d ≤ B₁ + Transfer.charge d b ∧ B₁ + Transfer.charge d b < B + ε := by
  obtain ⟨d,b,hd,hb,_,he⟩ := Transfer.sharp hε
  refine ⟨d,b,hd,hb,infimum.1 ⟨d,hd,rfl⟩,?_,by rw [B];linarith⟩
  rw [price_eq hd.test]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro e _
  refine integral_mono_ae (hd.test e) (Transfer.raw_integrable hd hb e) ?_
  filter_upwards [Transfer.domain_ae e,Transfer.interior] with x hx hy
  exact mul_le_mul_of_nonneg_left
    (Transfer.minimize (Transfer.cost_at hx) (Transfer.a₀_at hx) _ _).2 (density_pos hy).le

end Balance
end Moat
