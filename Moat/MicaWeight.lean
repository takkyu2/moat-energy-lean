module

public import Moat.MicaMajor
public import Moat.MicaStable
public import Moat.OrchardWeighted
public import Moat.TariffHigh
public import Moat.FluxRows

/-! # A pointwise integrable majorant with a floor at the smoothing radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Chords Moat.Shear Moat.Spectral Moat.Compass Moat.PairLog
variable {L : ℕ} [NeZero L] {k q : Site L}
    {α B w T t p r b σ η ρ δ : ℝ} {o : Bool}
local notation "𝑉" => volume L

variable {f μ : Site L → ℝ} {a : ℝ}
local notation "𝑱" => transverseMin α k
local notation "𝒕" => (g (momentum k)/w)
local notation "𝒙" => Orchard.distance σ w k
local notation "𝓒" => (4*π*jac o k)
local notation "𝑷₀" => PairLog.loss (transverseMin α k) w (PairLog.radius σ k)

theorem tax_eq (hw : 0 < w) (k : Site L) :
    PairLog.tax w k = (1+|g (momentum k)/w|)^2 := by
  rw [PairLog.tax,abs_div,abs_of_pos hw,add_div,div_self hw.ne',height]

theorem radius_bound (hw : 0 < w) (hσ : 0 < σ) (hs : (σ/w)^2 ≤ α) :
    𝒙^2 ≤ 𝒕^2+𝑱 := by
  unfold Orchard.distance PairLog.radius
  have hx : α ≤ 𝑱 := le_max_left ..
  rcases le_total σ (height k) with hh|hh
  · rw [max_eq_right hh,height,div_pow,sq_abs,←div_pow]
    exact le_add_of_nonneg_right ((sq_nonneg _).trans (hs.trans hx))
  rw [max_eq_left hh]
  exact (hs.trans hx).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem size (hα : 0 < α) (hk : α ≤ jac o k) :
    𝑱 ≤ 𝓒 ∧ 𝓒 ≤ 16 := by
  have he := hα.trans_le hk
  have hh : jac o k ≤ 4*π*jac o k := by
    linarith only [he,mul_le_mul_of_nonneg_right pi_gt_three.le he.le]
  refine ⟨le_trans (max_le hk ?_) hh,?_⟩
  · linarith only [he,Compass.min_le o k]
  have hb : jac o k ≤ 1 := s_range _
  linarith only [hb,mul_le_mul_of_nonneg_right pi_lt_four.le he.le]

theorem majorized (hw : 0 < w) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hs : Fiber.Stable true α B η ρ)
    (hk : Fiber.Fit true α B w ρ (turn o k) a) (ha : a ≠ 0) :
    α ≤ jac o k ∧ |𝒕| ≤ B ∧ a ≤ Fiber.major true η 𝓒 𝒕 := by
  obtain ⟨hf,x,y,hx,hy,hv⟩ := hk.2 ha
  rw [Fiber.g_turn] at hy hv
  have hj : α ≤ jac o k := hf.1 false
  have hb : |𝒕| ≤ B := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw,←height,←turn_height o]
    exact hf.2
  have hu : jac o k ≤ 1 := s_range _
  have h₁ := hα.trans_le hj
  have he (s : ℝ) : |s-s| ≤ ρ := by rwa [sub_self,abs_zero]
  have hh := hs hj hu hb hx hy (he _) (he _) (he _)
  exact ⟨hj,hb,hv.trans (le_of_mul_le_mul_left hh h₁)⟩

theorem weighted (hw : 0 < w) (hα : 0 < α) (hα' : α ≤ 1)
    (hσ : 0 < σ) (hσ' : (σ/w)^2 ≤ α)
    (hη : 0 ≤ η) (hη' : η*(1+B)^2 ≤ 1) (hρ : 0 ≤ ρ)
    (hs : Fiber.Stable true α B η ρ)
    (hk : Fiber.Fit true α B w ρ (turn o k) a) :
    (PairLog.tax w k * 𝑷₀)*a ≤ 66*Orchard.envelope α σ w k := by
  obtain ⟨hx,hx'⟩ := transverseMin_pos hα hα' k
  have he := Flux.loss_pos hw hσ hx hx' k
  rw [Orchard.envelope,Orchard.potential,Orchard.factor_eq hw,
    show 66*(𝑷₀/(𝑱+𝒙^2)) = 𝑷₀*(66/(𝑱+𝒙^2)) by ring,
    mul_comm (PairLog.tax w k),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  by_cases ha : a = 0
  · rw [ha,mul_zero];positivity
  obtain ⟨hj,hb,hv⟩ := majorized hw hα hρ hs hk ha
  obtain ⟨h₁,h₂⟩ := size hα hj
  rw [tax_eq hw]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    ((product_bound (hx.trans_le h₁) h₂ hb hη hη').trans
      (denominator hx h₁ (radius_bound hw hσ hσ')))

end Mica
end Moat
