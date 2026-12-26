module

public import Moat.CarawayCanonical
public import Moat.CarawayPick
public import Moat.BalanceValue

/-! # A lower bound with the optimal constant from the two signed profiles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

theorem quartet_profile_lower (u : Repulsion) {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) {K : ℝ} (hk : K < Caraway.coefficient φ β u) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → K ≤ additiveCoeff γ u n := by
  obtain ⟨ξ,hξ,hξ',hb⟩ := Caraway.pick hk
  have hp := Truncated.parameter_nonneg u
  have he := Caraway.canonical u hφ hβ (add_pos_of_nonneg_of_pos hp hξ)
    (le_add_of_nonneg_right hξ.le) (add_le_add le_rfl hξ') hξ hξ' hb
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

def quartetCoefficient (u : Repulsion) :=
  -(LZ.B+24*π*𝑰*u.inverse)/𝑰^2

theorem quartet_additive_lower (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ →
      quartetCoefficient u - ε ≤ additiveCoeff γ u n := by
  have hi := phaseI_pos
  obtain ⟨φ,β,hφ,hβ,-,-,h⟩ := Balance.both (show 0 < ε*𝑰^2 by positivity)
  apply quartet_profile_lower u hφ hβ
  unfold quartetCoefficient Caraway.coefficient
  field_simp
  linarith only [h]

end Moat
