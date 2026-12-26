module

public import Moat.CanopyLabel

/-! # A common transverse budget after rotation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


omit [NeZero L] in
theorem fourth (p : Spoke.Slice L h (r*τ) r d τ) (ht : τ ≤ 1/4) :
    Spoke.Slice L h (r*(1/4)) r d (1/4) :=
  ⟨p.pos,p.mesh,p.inner.trans (mul_le_mul_of_nonneg_left ht p.rpos.le),le_rfl,p.factor,
    p.ratio.trans ht,by norm_num,by norm_num⟩

theorem compare (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N)
    (p : Spoke.Slice L h (r*τ) r d τ) (ht : τ ≤ 1/4) (j : ℕ) :
    Spoke.budget (rotated ψ) N j h r d (1/4) ≤ 32*Spoke.budget ψ N j h r d τ := by
  have hh := p.pos
  have hr := p.rpos
  have hτ := p.tau
  have hd := p.dpos
  have hv := volume_pos L
  have hu : τ ≤ Spoke.angular d τ := by
    refine le_add_of_le_of_nonneg ?_ (sqrt_nonneg _)
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hτ.le]
    nlinarith only [ht,hτ]
  have h₁ : Spoke.angular d (1/4) ≤ 2 := by
    have h₀ : √((1:ℝ)/4) ≤ 1 := sqrt_le_one.mpr (by norm_num)
    exact add_le_add h₀ (sqrt_le_one.mpr (by linarith [p.ratio])) |>.trans_eq (by norm_num)
  have h₂ : 1/r ≤ Spoke.angular d τ/(r*τ) := by
    rw [div_le_div_iff₀ hr (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu hr.le]
  have h₃ : Spoke.angular d (1/4)/(r*(1/4)) ≤ 8*(Spoke.angular d τ/(r*τ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    rw [←mul_div_assoc (8:ℝ) 1 r,div_le_div_iff₀ (by positivity) hr]
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le]
  have h₄ : Spoke.rate L N r d (1/4) ≤ 8*Spoke.rate L N r d τ := by
    have h₀ : √(volume L/(1/4)) ≤ √(volume L/τ) :=
      sqrt_le_sqrt (div_le_div_of_nonneg_left hv.le hτ ht)
    unfold Spoke.rate
    linarith only [h₀,sqrt_nonneg (volume L/τ),mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg (N:ℝ))]
  have hr₀ : 0 ≤ Spoke.rate L N r d τ := by unfold Spoke.rate Spoke.angular; positivity
  have hr₁ : 1/r*√N ≤ (√j+1)*Spoke.rate L N r d τ :=
    (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)).trans ((le_add_of_nonneg_left
      (sqrt_nonneg _)).trans (le_mul_of_one_le_left hr₀ (by linarith [sqrt_nonneg (j:ℝ)])))
  have hr₂ : count (rotated ψ) h (1/4) / (r*(1/4)) ≤ 16*(1/r*√N) := by
    refine le_trans (div_le_div_of_nonneg_right
      (count_le (turn_state hψ) hh (by rwa [turn_kinetic]) _) (by positivity)) ?_
    apply le_of_eq
    field_simp
    ring
  have hp : 0 ≤ count ψ h τ / (r*τ) := div_nonneg (count_pos ..) (by positivity)
  rw [Spoke.budget,Spoke.budget,mul_left_comm (32:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (√j+1)*Spoke.rate L N r d (1/4)+count (rotated ψ) h (1/4)/(r*(1/4)) ≤
    32*((√j+1)*Spoke.rate L N r d τ+count ψ h τ/(r*τ))
  linarith only [hp,hr₂,hr₁,mul_nonneg (by positivity : (0:ℝ) ≤ √j+1) hr₀,
    mul_le_mul_of_nonneg_left h₄ (by positivity : (0:ℝ) ≤ √j+1)]

end Canopy
end Moat
