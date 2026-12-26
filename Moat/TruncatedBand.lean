module

public import Moat.TruncatedBulk

/-! # Sufficiency of an all-state hard-core lower bound on arbitrary fixed bands
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Truncated
open Crush
variable {L N M : ℕ} [NeZero L] {ψ : Wave (Site L)} {u : Repulsion}
    {a b t x y d n μ : ℝ}


open Contour
def band (b : ℝ) (ψ : Wave (Site L)) :=
  ∑ k : Site L with g (momentum k)^2 ≤ b, g (momentum k)^2 * ‖mode k ψ‖^2

theorem band_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ψ : Wave (Site L)) :
    band b ψ ≤ (1+a*b)*cost a ψ :=
  window ha ψ _ (fun _ hk => (mem_filter.mp hk).2) hb

theorem room (ha : 0 ≤ a) (hd : 0 < d) (hd' : d < 1/phaseI) :
    ∃ b : ℝ, 0 < b ∧ (1+a*b)*d < 1/phaseI := by
  refine ⟨(1/phaseI-d)/(1+a*d),div_pos (by linarith) (by positivity),?_⟩
  have := phaseI_pos
  field_simp
  linarith only [show d*phaseI < 1 from (lt_div_iff₀ phaseI_pos).mp hd']

/-- This implication does not presume an asymptotic formula or translation invariance
for the input states. The band may be arbitrarily narrow but is fixed before density. -/
theorem leading_of_band {γ : ℝ} (hγ : 0 < γ) (u : Repulsion)
    (h : ∀ C b d : ℝ, 0 < C → 0 < b → 0 < d → d < 1/phaseI →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ᶠ L in atTop,
        ∀ [NeZero L] {M} {φ : Wave (Site L)}, State .hard M φ →
          (1-η)*n ≤ density L M → density L M ≤ (1+η)*n →
          kinetic φ ≤ C*diluteScale n * volume L →
          d*diluteScale n * volume L ≤ band b φ) :
    Spec.Leading γ u := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨d,hd,hd'⟩ := exists_between
      (max_lt hc (one_div_pos.mpr phaseI_pos))
    have hp := (le_max_right ..).trans_lt hd
    have ha := parameter_nonneg u
    obtain ⟨b,hb,hr⟩ := room ha hp hd'
    obtain ⟨η,hη,hb'⟩ := h ((1+9*parameter u)*d) b _ (by positivity) hb (by positivity) hr
    filter_upwards [Dilute.small,hb',movement (mul_pos (lossPrice_pos u) hη) d]
      with n hn hf hm
    have he : d*diluteScale n ≤ reduced u n := by
      rw [mul_assoc] at hm
      refine lower hn.1 hn.2.1 hη hm ?_
      filter_upwards [hf] with L hL
      intro inst M φ hφ hl hu hk
      have hw := (hL hφ hl hu (by simpa only [mul_assoc] using hk)).trans
        (band_le ha hb.le φ)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+parameter u*b)
      simpa only [mul_assoc] using hw
    have hs := Dilute.scale_pos hn.1 hn.2.2
    refine ((le_max_left ..).trans_lt hd).trans_le ?_
    rw [le_div_iff₀ (by positivity),mul_left_comm d γ]
    exact mul_le_mul_of_nonneg_left he hγ.le
  · intro d hd
    filter_upwards [Dilute.small,sharp_upper d hd] with n hn he
    have hs := Dilute.scale_pos hn.1 hn.2.2
    rw [div_lt_iff₀ (by positivity),mul_left_comm d γ]
    exact he γ hγ u

end Truncated
end Moat
