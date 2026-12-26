module

public import Moat.DriftDenom
public import Moat.DriftScalar

/-! # Positivity of the shifted denominator and integrability of the split terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {v : Bool → Momentum} {d : Bool}
variable {z : Momentum → ℝ}

theorem far (h : Params x p q) (hz : Change x a q z)
    (hk : 2*x^64 < radius q k) : x^128 ≤ denom p a z k := by
  have hx := h.pos
  have hh := (abs_le.mp (global_diff h hz k)).1
  have hr := pow_le_pow_left₀ (by positivity) hk.le 2
  have hn : denom q a 0 k = (radius q k)^2+a^2 := by
    simp [denom,radius_sq,h₂]
  rw [hn] at hh
  nlinarith [h.mono (i := 128) (j := 300),sq_nonneg a,pow_nonneg hx.le 128]

theorem positive (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) (hk : k ∈ zone) :
    0 < denom p a z k := by
  rcases lt_or_ge (2*x^64) (radius q k) with hl|hl
  · exact (pow_pos h.pos _).trans_le (far h hz hl)
  obtain ⟨v,hv⟩ := h.roots
  have he : ∃ d, k ∈ box x q v d := by
    rcases cover h hv hk hl with hh|hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  obtain ⟨d,hd⟩ := he
  have hb : k-v d ∈ box x q 0 d := by
    rw [base_mem,show k-v d-center q d = k-(center q d+v d) by abel]
    exact box_mem.mp hd
  have hh := (peak_diff h.toSmall (fixed_pos q _ ha) (local_diff h hz hv hb)).1
  rwa [sub_add_cancel] at hh

def inverseRow (p : Momentum) (a : ℝ) (z : Momentum → ℝ) (k : Momentum) :=
  1 / denom p a z k

theorem inverse_cont (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) :
    ContinuousOn (inverseRow p a z) zone :=
  continuousOn_const.div (denom_continuous p a hz.1).continuousOn
    (fun _ hk => (positive h ha hz hk).ne')

theorem clip_cont (h : Small x) (p : Momentum) (a : ℝ) (hc : Continuous z) :
    Continuous (fun k => clipped x (denom p a z k)) :=
  continuous_const.div ((denom_continuous p a hc).max continuous_const)
    (fun _ => (lt_of_lt_of_le (pow_pos h.pos 128) (le_max_right _ _)).ne')

theorem peak_cont (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) :
    ContinuousOn (fun k => peak x (denom p a z k)) zone :=
  (inverse_cont h ha hz).sub (clip_cont h.toSmall p a hz.1).continuousOn

theorem split_row (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) :
    (∫ k in zone, inverseRow p a z k) = (∫ k in zone, clipped x (denom p a z k)) +
      (∫ k in zone, peak x (denom p a z k)) := by
  have hi := (inverse_cont h ha hz).integrableOn_compact (μ := 𝕍) zone_compact
  have hc := (clip_cont h.toSmall p a hz.1).continuousOn.integrableOn_compact (μ := 𝕍) zone_compact
  unfold peak inverseRow at *
  rw [integral_sub hi hc]
  ring

end Drift
end Moat
