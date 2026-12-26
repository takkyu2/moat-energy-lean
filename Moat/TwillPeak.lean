module

public import Moat.TwillNear

/-! # Lower bounds under the existing axial average
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

open Moat.Cloud Moat.Pane
variable {Z : Finset (Site L)} {v : Site L}

theorem brick_min (h : Frame r (pieces L r)) (hv : v ∈ part L (1/(r*L))) (y : Site L) :
    1/2 ≤ ‖brick (pieces L r) (y+v) y‖ := by
  let Z := pieces L r
  have hp : 0 < (Z.card:ℝ) := h.pos
  have hz : (Z.card:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : brick Z (y+v) y - 1 = (∑ k ∈ Z, (phase k v-1)) / Z.card := by
    rw [brick_phase,sub_eq_iff_eq_add,div_eq_iff hz]
    simp only [←phase_neg,←phase_add,show y+v+ -y = v by abel,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      div_mul_cancel₀ _ hz,add_mul,one_mul,sub_add_cancel]
  have hh : ‖brick Z (y+v) y - 1‖ ≤ 1/2 := by
    rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ hp]
    refine (norm_sum_le ..).trans ((sum_le_sum fun k hk =>
      near_all h.1 (by linarith only [h.2.1]) hk hv).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have ht := norm_sub_norm_le (1:ℂ) (brick Z (y+v) y)
  rw [norm_one,norm_sub_rev] at ht
  change _ ≤ ‖brick Z _ _‖
  linarith only [ht,hh]

theorem window_brick (h : Frame r Z) (x y : Site L) :
    Axial.window Z x y = Axial.peak Z * ‖brick Z x y‖^8 := by
  have hp := frac_pos h.pos
  have he := (eq_div_iff hp.ne').mp (brick_norm Z x y)
  rw [Axial.window,Axial.factor,norm_mul,norm_mul,norm_pow,←he,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (√(Axial.normSq Z))⁻¹),
    Axial.peak]
  ring

theorem near_window (h : Frame r (pieces L r)) (hv : v ∈ part L (1/(r*L))) (y : Site L) :
    r^2/262144 ≤ Axial.window (pieces L r) (y+v) y := by
  rw [window_brick h]
  exact le_trans (le_of_eq (show r^2/262144 = r^2/1024*((1:ℝ)/2)^8 by ring))
    (mul_le_mul (Axial.coarse h) (pow_le_pow_left₀ (by norm_num) (brick_min h hv y) _)
      (by positivity) ((frac_pos h.pos).trans_le (Axial.peak_ge h)).le)

end Twill
end Moat
