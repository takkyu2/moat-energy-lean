module

public import Moat.GaugeDiagonal

/-! # A joint box and dilute limit with explicit room for logarithmically receding cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

omit [NeZero L] in
theorem lead_rate (h : Scale x L α B w) (hb : 1/B ≤ r) :
    leadError x r B ≤ 224*r := by
  have hx := h.pos
  have hr := (one_div_pos.mpr h.range).trans_le hb
  have h₁ : x^6 ≤ x := by simpa using h.mono (i:=1) (j:=6)
  have ht : x ≤ 1/B := (le_div_iff₀ h.range).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hx).mp h.bound)
  have hm := mul_le_mul_of_nonneg_right pi_lt_four.le hr.le
  have hh := mul_le_mul_of_nonneg_left hb pi_pos.le
  have he := mul_le_mul_of_nonneg_right (h₁.trans (ht.trans hb)) pi_pos.le
  rw [leadError,show 4*π/B = 4*(π*(1/B)) by ring]
  linarith only [hm,hh,he,mul_comm π r]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W T : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]

theorem error_zero (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop) (hi : ∀ e, Integrable (onChart G e) chartMeasure) :
    Tendsto (fun i => 8*(X i^6*π) + deficit (A i) (Y i) G) l (𝓝 0) := by
  simpa using (Tendsto.add (((hx.pow 6).mul_const π).const_mul 8) (deficit_zero ha hb hi))

theorem contact_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i)) :
    Tendsto (fun i => normAvg (W i) (pick (L:=P i) (A i) (Y i) (W i) contact))
      l (𝓝 (contactD*phaseI^2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (error_zero hx ha hb contact_chart.1)
  filter_upwards [h] with i hi
  exact (Real.norm_eq_abs _).trans_le (contact_energy hi)

theorem diagonal_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop) (ht : Tendsto (fun i => |log (1/W i)| * T i) l (𝓝 0))
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧
      4 ∣ P i ∧ 1/Y i ≤ T i ∧ 4*A i ≤ T i^2) :
    Tendsto (fun i => diagonal (P i) (A i) (Y i) (W i) - phaseI*log (1/W i))
      l (𝓝 Balance.massive) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := (ht.const_mul 448).add ((error_zero hx ha hb constant_integrable).div_const 2)
  simp only [mul_zero,zero_div,add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [h] with i hi
  obtain ⟨hi,hd,hr,hc⟩ := hi
  have ht' : 0 ≤ T i := le_trans (one_div_nonneg.mpr hi.range.le) hr
  rw [Real.norm_eq_abs,sub_sub]
  refine (diagonal_bound hd hi ht' hc).trans ?_
  rw [diagonalError]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left (lead_rate hi hr) (by positivity : 0 ≤ 2*|log (1/W i)|)).trans_eq
    (by ring)

end Gauge
end Moat
