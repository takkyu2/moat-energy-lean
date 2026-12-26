module

public import Moat.CanopyClock
public import Moat.WrenCanonical

/-! # Exact bare clock and vanishing diagonal drift in the canonical scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

theorem gap_eq (hρ : 0 < ρ) (hl : 1 < ell ρ) :
    log (1/W ρ)-Y ρ^2/2 = log (1+log (ell ρ)/ell ρ)/2 := by
  have hy : 0 < Y ρ := sqrt_pos.mpr (twice_pos hl)
  have hh : Y ρ^2 = twiceLog ρ := sq_sqrt (twice_pos hl).le
  have he := zero_lt_one.trans hl
  have hr : 1+log (ell ρ)/ell ρ = Y ρ^2/ell ρ := by rw [hh,twiceLog];field_simp
  rw [Canopy.log_width hρ hy,hr,log_div (by positivity) he.ne',log_pow]
  push_cast
  unfold twiceLog at hh
  linarith only [hh]

theorem times : Tendsto (fun ρ => log (1/W ρ)-Y ρ^2/2) 𝓵 (𝓝 0) := by
  have hh := ((log_ell_div.const_add 1).log (by norm_num)).div_const 2
  simp only [add_zero,log_one,zero_div] at hh
  exact hh.congr' (Dilute.small.mono fun _ hn => (gap_eq hn.1 hn.2.2).symm)

theorem drift : Tendsto (fun ρ => Y ρ^(-10:ℤ)*log (1/W ρ)) 𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ Canopy.vanish
  · filter_upwards [Canopy.base] with ρ s
    exact mul_nonneg s.decay.pos.le (zero_le_one.trans s.log_width)
  filter_upwards [Canopy.base,Dilute.small] with ρ s hρ
  have hl : 1 < ell (X ρ^1600) := by rw [root hρ.1];exact hρ.2.2
  have he : Y ρ^2 = twiceLog (X ρ^1600) := by rw [root hρ.1];exact sq_sqrt (twice_pos hρ.2.2).le
  have hh := close_log s.xpos s.pos hl he
  exact (mul_le_mul_of_nonneg_left hh s.decay.pos.le).trans
    ((s.decay.mul (((s.log_base.pow 2).div (s.C 2)).add s.unit)).le (Bough.tax s))

theorem narrow : Tendsto X 𝓵 𝓵 :=
  tendsto_nhdsWithin_iff.mpr ⟨Canopy.zero,Eventually.of_forall fun n => Canopy.positive n⟩

end Acorn
end Moat
