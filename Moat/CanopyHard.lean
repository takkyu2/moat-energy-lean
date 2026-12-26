module

public import Moat.CanopyPenalty

/-! # Removing the hard-core projection penalty after taking the dilute limit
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
theorem aim_mono {a b : ℝ} (h : a ≤ b) (n : ℝ) : aim a n ≤ aim b n := by
  have hw : 0 ≤ W n := div_nonneg (pow_nonneg (positive n).le _) (sqrt_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))

theorem upper (u : Repulsion) (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, reduced u n ≤ aim (constantTerm u+ε) n := by
  cases u with
  | finite v hv => exact (penalties hv hε).mono fun _ hn => hn.1
  | hard =>
    have h : Tendsto (fun c : ℝ => rigidity/c) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (h.eventually (ge_mem_nhds (half_pos hε)))).exists
    have hv : 0 < 2*(9+c) := by positivity
    have hh : Larch.ideal (2*(9+c)) ≤ constantTerm .hard := by
      rw [Larch.ideal,constantTerm,Repulsion.inverse,Repulsion.strength,inv_zero,mul_zero,sub_zero]
      have hi := contactD_pos
      exact sub_le_self _ (by positivity)
    filter_upwards [penalties hv (half_pos hε)] with n hn
    exact (hn.2 c hc rfl).trans (aim_mono (by linarith only [hc',hh]) n)

end Canopy
end Moat
