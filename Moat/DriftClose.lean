module

public import Moat.DriftSlope
public import Moat.DriftScale

/-! # Local and global distance from the transverse pair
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

theorem pair_shift (p q k : Momentum) :
    |radius p k - radius q k| ≤ 2*‖q-p‖ := by
  have he := length_diff (g k) (g (Q-p-k)) (g k) (g (Q-q-k))
  rw [sub_self,abs_zero,zero_add] at he
  refine he.trans ((g_lipschitz _ _).trans_eq ?_)
  rw [show Q-p-k-(Q-q-k) = q-p by abel]

theorem local_bound (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q)
    (d : Bool) (hk : ‖k-center q d‖ ≤ x^50) :
    ‖k-center q d‖ ≤ 4 * radius q k / x := by
  have hx := h.pos
  have hj' := hx.trans_le hj
  have hl := (le_div_iff₀ hj').mp (lin_bound hj' (v := k-center q d))
  have ht := (abs_le.mp (pair_taylor hq k d)).1
  have hc : 16*x^50 ≤ x := by simpa using h.drop (i := 1) (j := 50) (C := 16)
  have hd : 16 * ‖k-center q d‖ ≤ x := by linarith
  rw [le_div_iff₀ hx]
  nlinarith [norm_nonneg (k-center q d)]

theorem near_center (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q) (hk : k ∈ zone)
    (hr : radius q k ≤ 2*x^64) : ∃ d, ‖k-center q d‖ ≤ x^55 := by
  have hx := h.pos
  have hp := hx.trans_le hj
  have ht := h.tiny hj
  have hm := ellipses_upper hq hp ht (show k ∈ sublevel q (2*x^64) from ⟨hk,hr⟩)
  have h₁ : 2*(2*x^64 + radErr q (2*x^64)) / J q ≤ x^55 := by
    rw [div_le_iff₀ hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (pow_nonneg hx.le 55))
    have h₂ := err_le hp (by positivity) ht
    rw [←pow_succ]
    change _ ≤ x^56
    linarith [h.drop (i := 56) (j := 64) (C := 6)]
  rcases hm with hm|hm
  · exact ⟨false,(ellipse_close hp hm).trans h₁⟩
  · exact ⟨true,(ellipse_close hp hm).trans h₁⟩

end Drift
end Moat
