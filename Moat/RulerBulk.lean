module

public import Moat.RulerTruncated

/-! # The thermodynamic lower bound at arbitrary fixed repulsion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L N : ℕ} {a x y : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒏" => x^1600
local notation "𝒘" => (x^800/y)
local notation "𝑹" => (𝒏*volume L)
local notation "𝒦" => (𝑰/2+buffer a/y^2)
set_option exponentiation.threshold 6000
open Moat.Truncated
variable {u : Repulsion}
local notation "𝜇" => lossPrice u
local notation "𝑷" => parameter u
theorem bulk (hx : 0 < x) (hy : 10^200 ≤ y) (hs : x*y^depth ≤ 1)
    (hc : ample (comparison u) y) (hμ : 1/y ≤ 𝜇) (hu : 1+9*𝑷 ≤ 𝑰*y)
    (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1) :
    aim (comparison u) x y ≤ reduced u 𝒏 := by
  have hL := base_eventually hx hy hs
  obtain ⟨L,s⟩ := hL.exists
  have ha := (comparison_pos u).le
  refine Truncated.lower s.density.pos (s.density.lt s.unit) s.eps
    (s.comparison_loss ha hc hμ) ?_
  filter_upwards [hL] with K t
  intro hK M φ hφ h₁ h₂ he
  have hv := volume_pos K
  have hq : Particles t M := by
    rw [density,le_div_iff₀ hv] at h₁
    rw [density,div_le_iff₀ hv] at h₂
    exact ⟨by rw [←mul_assoc];exact h₁,by rw [←mul_assoc];exact h₂⟩
  have ht := mul_le_mul_of_nonneg_right (t.comparison_ceiling ha hu) hv.le
  rw [mul_assoc (1+9*𝑷)] at ht
  exact (finite_cost t ha hc hl ho hq hφ (he.trans ht)).trans (compare_cost u φ)

end Ruler
end Moat
