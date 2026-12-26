module

public import Moat.CanopyScales

/-! # Rounding the two canonical box dimensions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
theorem round (hx : 0 < x) (hx' : x ≤ 1) (k : ℕ) :
    1/x^k ≤ (J x k:ℝ) ∧ (J x k:ℝ) ≤ 3*(1/x^k) := by
  have hh := (one_le_div (pow_pos hx k)).mpr (pow_le_one₀ hx.le hx')
  rw [J,Nat.cast_add,Nat.cast_one]
  constructor
  · exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [hh,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/x^k)]

theorem lengths (s : Base (B (X n)) (X n) (Y n)) :
    Ruler.Range s (P n:ℝ) 0 (-860) 0 2 ∧ Ruler.Range s (R n:ℝ) 0 (-820) 0 2 := by
  obtain ⟨h₁,h₂⟩ := round s.xpos (s.axis.le s.unit) 860
  obtain ⟨h₃,h₄⟩ := round s.xpos (s.axis.le s.unit) 820
  have hl := s.unit.div (s.axis.pow 860)
  have hr := s.unit.div (s.axis.pow 820)
  constructor
  · rw [P,Nat.cast_mul,Nat.cast_ofNat]
    exact (s.C 4).mul (hl.weaken h₁ h₂ ((s.C 3).mul hl))
  exact (hr.weaken h₃ h₄ ((s.C 3).mul hr)).adapt

theorem frames (hz : LogShell.Constants β Z 256)
    (ht : Tendsto (fun n => S n^2/W n^2/2-log (1/W n)) 𝓵 (𝓝 0)) :
    ∀ᶠ n in 𝓵, ∃ s : Base (B (X n)) (X n) (Y n), Bough.Room s (P n) (R n) β Z := by
  have hx : Tendsto X 𝓵 (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨zero,Eventually.of_forall fun i => positive i⟩
  have hh := ht.abs
  rw [abs_zero] at hh
  filter_upwards [base,infinity.eventually (eventually_ge_atTop Z),
    hx.eventually Drift.eventually_small,hh.eventually (ge_mem_nhds zero_lt_one)]
      with n s hZ hX hT
  obtain ⟨hl,hr⟩ := lengths s
  exact ⟨s,hX,hz,hZ,hT,dvd_mul_right ..,hl,hr⟩

end Canopy
end Moat
