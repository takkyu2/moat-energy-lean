module

public import Moat.ChestnutCanonical
public import Moat.AcornResidual

/-! # Unconditional lower bound for every signed endpoint profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

theorem endpoint_additive_lower (u : Repulsion) {φ : Momentum → ℝ} (hφ : LZ.Profile φ) {K : ℝ} (hk : K < Chestnut.coefficient φ u) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → K ≤ additiveCoeff γ u n := by
  obtain ⟨ξ,hξ,hb⟩ := Chestnut.pick hk
  have hp := Truncated.parameter_nonneg u
  have he := Chestnut.canonical u hφ (add_pos_of_nonneg_of_pos hp hξ)
    (le_add_of_nonneg_right hξ.le) hξ hb
  filter_upwards [Dilute.small,he] with n hn h
  intro γ hγ
  have ht : 0 < E₁ n := div_pos (base_pos hn.1 hn.2.2) (twice_pos hn.2.2)
  have hy : 0 < Canopy.Y n := sqrt_pos.mpr (twice_pos hn.2.2)
  have hs : (Canopy.Y n)^2 = twiceLog n := sq_sqrt (twice_pos hn.2.2).le
  have hh : E₀ n = ((Canopy.X n)^1600)^2*((Canopy.X n)^800/Canopy.Y n) := by
    have h₀ := Ruler.scale_id (Canopy.positive n) hy (by rw [Canopy.root hn.1];exact hs)
    rw [Canopy.root hn.1] at h₀ ⊢
    exact h₀
  rw [additiveCoeff,energy,mul_div_cancel_left₀ _ hγ.ne',le_div_iff₀ ht,le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) h
  rw [Jade.bound,Jade.ceiling,div_inv_eq_mul,hs,←hh,E₁];ring


def endpointConstant (φ : Momentum → ℝ) (u : Repulsion) :=
  2*(LZ.B₁+Transfer.charge φ 0)/Contour.phaseI + 48*π*u.inverse

theorem endpoint_eq (φ : Momentum → ℝ) (u : Repulsion) :
    -(𝑰*Chestnut.coefficient φ u)*2 = endpointConstant φ u := by
  have hi := phaseI_pos
  rw [Chestnut.coefficient,endpointConstant]
  field_simp; ring

theorem endpoint_residual_ceiling (u : Repulsion) {φ : Momentum → ℝ} (hφ : LZ.Profile φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → residual γ u n ≤ endpointConstant φ u+ε := by
  have hi := phaseI_pos
  have hh := endpoint_additive_lower u hφ (sub_lt_self (Chestnut.coefficient φ u)
    (show 0 < ε/(4*𝑰) by positivity))
  apply Acorn.ceiling_of u hh
  rw [←endpoint_eq]
  field_simp
  linarith only [hε]

end Moat
