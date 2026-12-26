module

public import Moat.DriftDistortion

/-! # A shifted pair with a variable mass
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

/-- Local accuracy and a global uniform bound on the variation of the added mass. -/
def Change (x a : ℝ) (q : Momentum) (z : Momentum → ℝ) : Prop :=
  Continuous z ∧ (∀ k, |z k| ≤ x^320) ∧
    ∀ i k, ‖k-center q i‖ ≤ 2*x^50 → |z k| ≤ x^24*a^2

def denom (p : Momentum) (a : ℝ) (z : Momentum → ℝ) (k : Momentum) :=
  h₂ (Q-p) k + a^2 + z k

theorem denom_continuous (p : Momentum) (a : ℝ) (hc : Continuous z) :
    Continuous (denom p a z) := by
  unfold denom h₂ g
  fun_prop

theorem fixed_pos (q k : Momentum) (ha : 0 < a) : 0 < denom q a 0 k := by
  simp only [denom,h₂,Pi.zero_apply]
  positivity

theorem static (h : Small x) (q : Momentum) (a : ℝ) : Change x a q 0 := by
  have := h.pos
  refine ⟨continuous_const,fun _ => ?_,fun _ _ _ => ?_⟩ <;> simp only [Pi.zero_apply,abs_zero] <;>
    positivity

theorem global_diff (h : Params x p q) (hz : Change x a q z) (k : Momentum) :
    |denom p a z k - denom q a 0 k| ≤ x^300 := by
  have hx := h.pos
  have hl := (pair_shift p q k).trans (mul_le_mul_of_nonneg_left h.move zero_le_two)
  have he : |(radius p k)^2 - (radius q k)^2| ≤ 16*(2*x^320) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (radius_nonneg _ _) (radius_nonneg _ _))]
    exact mul_le_mul (by linarith [radius_le p k,radius_le q k]) hl (abs_nonneg _) (by positivity)
  rw [show denom p a z k - denom q a 0 k = ((radius p k)^2-(radius q k)^2) + z k by
    simp only [denom,radius_sq,h₂,Pi.zero_apply];ring]
  exact (abs_add_le _ _).trans ((add_le_add he (hz.2.1 k)).trans
    (by linarith [h.drop (C := 33) (i := 300) (j := 320)]))

theorem local_diff (h : Params x p q) (hz : Change x a q z) (hv : Roots x p q v)
    (hk : k ∈ box x q 0 d) :
    |denom p a z (k+v d) - denom q a 0 k| ≤ x^24 * denom q a 0 k := by
  have h₁ := translated h hv hk
  have hm : k+v d ∈ box x q v d := by
    rw [box_mem,add_sub_add_right_eq_sub];exact base_mem.mp hk
  have hw := hz.2.2 d _ (box_close h.toSmall hv hm)
  simp only [denom,Pi.zero_apply,add_zero]
  rw [show h₂ (Q-p) (k+v d) + a^2 + z (k+v d) - (h₂ (Q-q) k + a^2) =
    h₂ (Q-p) (k+v d) - h₂ (Q-q) k + z (k+v d) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right
    (h.mono (by decide)) (by unfold h₂;positivity))) hw)

end Drift
end Moat
