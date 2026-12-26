module

public import Moat.AcornConstant
public import Moat.AcornCanonical

/-! # Unconditional lower bound by the bare three-body constant
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

theorem bare_additive_lower (u : Repulsion) {K : ℝ} (hk : K < Acorn.coefficient u) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → K ≤ additiveCoeff γ u n := by
  obtain ⟨ξ,hξ,hb⟩ := Acorn.pick hk
  have hp := Truncated.parameter_nonneg u
  have he := Acorn.canonical u (add_pos_of_nonneg_of_pos hp hξ)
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

end Moat
