module

public import Moat.JadeResult
public import Moat.CanopyUpper
public import Moat.RulerLimit

/-! # A strict additive ceiling above all canonical energies in the bulk limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Jade
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral
variable {L N : ℕ} [NeZero L] {x y θ p τ δ η a D : ℝ}
    {n : ℕ} {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝒏" => x^1600
local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒓" => (1+𝒆)
local notation "𝑰₁" => Contour.phaseI
local notation "𝑪" => Truncated.cost a ψ
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)

open Moat.Dilute Moat.Truncated
variable {ρ K : ℝ} {u : Repulsion}
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => parameter u
local notation "𝝁" => lossPrice u
local notation "𝒶" => comparison u

def ceiling (K y : ℝ) := (1/𝑰₁+K/y^2)⁻¹

def bound (K x y : ℝ) := (x^1600)^2*(x^800/y)/ceiling K y

theorem tend (K : ℝ) : Tendsto (ceiling K) atTop (𝓝 𝑰₁) := by
  have ht : Tendsto (fun y : ℝ => K/y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hh := (tendsto_const_nhds (x:=1/𝑰₁)).add ht
  rw [add_zero] at hh
  unfold ceiling
  simpa only [one_div,inv_inv] using!
    hh.inv₀ (div_pos one_pos Contour.phaseI_pos).ne'

theorem above (u : Repulsion) (hk : constantTerm u < K) :
    ∀ᶠ ρ in 𝓵, reduced u ρ < bound K (Canopy.X ρ) (Canopy.Y ρ) := by
  filter_upwards [Dilute.small,Canopy.estimate u (half_pos (sub_pos.mpr hk))]
    with ρ hρ hc
  have hx := Canopy.positive ρ
  have hy : 0 < Canopy.Y ρ := sqrt_pos.mpr (twice_pos hρ.2.2)
  have he : (Canopy.Y ρ)^2 = twiceLog ρ := sq_sqrt (twice_pos hρ.2.2).le
  have hh : E₀ ρ = ((Canopy.X ρ)^1600)^2*((Canopy.X ρ)^800/Canopy.Y ρ) := by
    have h₀ := scale_id hx hy (by rw [Canopy.root hρ.1];exact he)
    rw [Canopy.root hρ.1] at h₀ ⊢
    exact h₀
  have hp : 0 < E₁ ρ := div_pos (base_pos hρ.1 hρ.2.2) (twice_pos hρ.2.2)
  apply lt_of_le_of_lt hc
  apply lt_of_lt_of_eq (add_lt_add_right
    (mul_lt_mul_of_pos_right (show constantTerm u + (K-constantTerm u)/2 < K by
      linarith only [hk]) hp) (E₀ ρ/𝑰₁))
  rw [bound,ceiling,div_inv_eq_mul,he,←hh,E₁]
  ring

omit [NeZero L] in
theorem high (s : Base L x y) (hd : 𝑰₁/2 ≤ ceiling K y)
    (hu : 1+9*𝑷 ≤ 𝑰₁/2*y) : (1+9*𝑷)*bound K x y ≤ x^4000 := by
  have hy := s.pos
  have hi := (half_pos Contour.phaseI_pos).trans_le hd
  have he : bound K x y = x^4000/(ceiling K y*y) := by
    unfold bound
    field_simp
  rw [he,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (1+9*𝑷)]
  exact mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right hd hy.le)) (by positivity)

omit [NeZero L] in
theorem price (s : Base L x y) (hy : ample 𝒶 y) (hd : 𝑰₁/2 ≤ ceiling K y)
    (hμ : 1/y ≤ 𝝁) : bound K x y ≤ 𝝁*(𝒆/2*𝒏) := by
  have hh := (s.tolerance.div (s.C 2)).mul s.density
  have ht := (s.unit.div s.log_base).mul hh
  have hi := half_pos Contour.phaseI_pos
  rw [bound,div_le_iff₀ (hi.trans_le hd)]
  exact (((s.density.pow 2).mul s.width).le (ht.mul ((s.phase hy).div (s.C 2)))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hμ hh.pos.le) hd hi.le
      (ht.pos.le.trans (mul_le_mul_of_nonneg_right hμ hh.pos.le)))

end Jade
end Moat
