module

public import Moat.BrookRange

/-! # Parameter margins up to the reciprocal contour integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Harbor
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip Moat.Contour
variable {C₀ R₀ R₁ R₂ B₀ γ κ ρ ρ₀ τ₀ Λ D F β β₀ c g η : ℝ}
    {I : Type} [Fintype I] [Nonempty I]

theorem right {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, f y < g y :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) h

theorem below (hb : 0 < b) : ∀ᶠ y : ℝ in 𝓝[>] 0, y ≤ b :=
  (right continuous_id (continuous_const (y:=b)) hb).mono (fun _ h => h.le)

theorem positive : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := eventually_mem_nhdsWithin

theorem fit (C₀ : ℝ) (hD : D < 1/phaseI) :
    ∃ d ξ c ε a : ℝ, 1 < d ∧ d ≤ 2 ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 < c ∧
      0 < ε ∧ ε ≤ 1/2 ∧ 0 < a ∧ Willow.Fit D d ξ c ε a ∧
      (4*d*Tariff.price ξ ξ+1)*C₀*(3*ε) ≤ a := by
  have h₀ := (lt_div_iff₀ phaseI_pos).mp hD
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < Willow.input (y^2) y := by
    refine right continuous_const ?_ ?_
    · unfold Willow.input;fun_prop
    norm_num [Willow.input]
  have he : ∀ᶠ y : ℝ in 𝓝[>] 0,
      D*Willow.output (1+y) y (1+y) (y^2) y < Willow.input (y^2) y ^ 2 := by
    refine right ?_ ?_ ?_
    · unfold Willow.output Receiver.rate Tariff.price
      fun_prop
    · unfold Willow.input;fun_prop
    unfold Willow.output Receiver.rate Tariff.price Willow.input
    norm_num
    linarith only [h₀]
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0, (4*(1+y)*Tariff.price y y+1)*C₀*(3*y) < 1 := by
    refine right ?_ continuous_const ?_
    · unfold Tariff.price;fun_prop
    norm_num
  obtain ⟨y,⟨⟨⟨hy,hz⟩,hp⟩,hq⟩,hh⟩ :=
    ((((positive.and (below (by norm_num : (0:ℝ)<1/2))).and hi).and he).and hs).exists
  refine ⟨1+y,y,1+y,y^2,y,by linarith,by linarith,hy,by linarith,by linarith,
    by positivity,by nlinarith only [hy,hz],hy,⟨hp,hq⟩,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh.le hy.le]

end Harbor
end Moat
