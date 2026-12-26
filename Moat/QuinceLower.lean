module

public import Moat.QuinceCanonical
public import Moat.QuincePick
public import Moat.CarawayHard

/-! # The exact lower additive coefficient for every fixed repulsion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

theorem finite_profile_lower (u : Repulsion) (hu : 0 < u.strength)
    {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) {K : ℝ} (hk : K < Quince.coefficient φ β u) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → K ≤ additiveCoeff γ u n := by
  obtain ⟨ξ,hξ,hξ',hb,hK⟩ := Quince.pick hu hk
  have hp : 0 < Truncated.parameter u :=
    mul_pos (by norm_num : (0:ℝ) < 4) (inv_pos.mpr hu)
  have ha : ξ ≤ Ruler.comparison u := hξ'.trans (le_add_of_nonneg_left hp.le)
  have he := Quince.canonical u hφ hβ hξ ha hp hb hξ (sub_add_cancel _ _).le hξ hξ' hK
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

theorem sharp_additive_lower (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → constantTerm u-ε ≤ additiveCoeff γ u n := by
  cases u with
  | hard =>
    simpa only [quartetCoefficient,constantTerm,Repulsion.inverse,Repulsion.strength,
      inv_zero,mul_zero,sub_zero,add_zero] using quartet_additive_lower .hard hε
  | finite u hu =>
    have hi := phaseI_pos
    obtain ⟨φ,β,hφ,hβ,-,-,h⟩ := Balance.both (show 0 < ε*𝑰^2 by positivity)
    apply finite_profile_lower (.finite u hu) hu hφ hβ
    unfold constantTerm Quince.coefficient
    field_simp
    linarith only [h]

end Moat
