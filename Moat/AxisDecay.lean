module

public import Moat.LZZero
public import Moat.Tilt

/-! # Anisotropic two-dimensional majorant for the square of nRow
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

variable {q D : Momentum}

theorem dx_le (D : Momentum) : |D.1| ≤ ‖D‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact le_max_left _ _

theorem dy_le (D : Momentum) : |D.2| ≤ ‖D‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs D.2]
  exact le_max_right _ _

theorem grad_bound (q D : Momentum) :
    |(grad q).1 * D.1| ≤ |D.1| ∧ |(grad q).2 * D.2| = J q * |D.2| := by
  simp only [abs_mul,grad,abs_neg,J]
  exact ⟨mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _),trivial⟩

theorem shift_bound (q D : Momentum) : |shift D q| ≤ 2 * ‖D‖ := by
  obtain ⟨hx,hy⟩ := grad_bound q D
  refine (abs_add_le _ _).trans ?_
  rw [hy,two_mul]
  exact add_le_add (hx.trans (dx_le D))
    ((mul_le_of_le_one_left (abs_nonneg _) (J_le q)).trans (dy_le D))

theorem delta_upper (q D : Momentum) : √(delta D q) ≤ 4*(1+‖D‖) := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) (dx_le D) 2
  have hs := pow_le_pow_left₀ (abs_nonneg _) (shift_bound q D) 2
  rw [sq_abs] at hx hs
  rw [sqrt_le_left (by positivity),delta]
  nlinarith [cost_le q,norm_nonneg D]

def smallK := (π/8) * omega (fun _ => 1)

theorem smallK_pos : 0 < smallK := mul_pos (by positivity) mass_pos

theorem K_lower (D : Momentum) : smallK / (1+‖D‖) ≤ K D := by
  rw [smallK,mul_div_right_comm,←omega_const]
  refine omega_mono (const_integrable _) (kRow_integrable D) ?_
  intro e z hz
  have hc := cost_inside e z hz
  rw [k_eval D hc,div_right_comm π (√(delta D (arc e z))) 2]
  have hr := sqrt_pos.mpr (delta_pos D hc)
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_left (delta_upper (arc e z) D) pi_pos.le]

theorem triangle (q D : Momentum) : J q * |D.2| ≤ |shift D q| + |D.1| := by
  obtain ⟨hx,hy⟩ := grad_bound q D
  rw [←hy,shift]
  have h := abs_sub ((grad q).1 * D.1 + (grad q).2 * D.2) ((grad q).1 * D.1)
  rw [add_sub_cancel_left] at h
  exact h.trans (add_le_add_right hx _)

theorem shift_lower (q D : Momentum) :
    (J q)^2 * D.2^2 ≤ 2 * ((shift D q)^2 + D.1^2) := by
  have hj : 0 ≤ J q := abs_nonneg _
  have h := pow_le_pow_left₀ (by positivity) (triangle q D) 2
  rw [mul_pow,sq_abs] at h
  have b := sq_nonneg (|shift D q| - |D.1|)
  nlinarith [sq_abs (shift D q),sq_abs D.1]

theorem axis_max (h : 0 < J q) (D : Momentum) :
    J q * ‖axisMap q D‖^2 ≤ D.1^2 + (J q)^2 * D.2^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖(axisMap q D).1‖ ‖(axisMap q D).2‖ with hl|hl
  · rw [max_eq_right hl,Real.norm_eq_abs,sq_abs,axisMap]
    dsimp
    rw [mul_pow,sq_sqrt h.le]
    nlinarith [sq_nonneg D.1]
  · rw [max_eq_left hl,Real.norm_eq_abs,sq_abs,axisMap]
    dsimp
    rw [div_pow,sq_sqrt h.le,mul_div_cancel₀ _ h.ne']
    exact le_add_of_nonneg_right (by positivity)

theorem delta_lower (h : 0 < J q) (D : Momentum) :
    J q * (1+‖axisMap q D‖^2) ≤ 12 * delta D q := by
  unfold delta
  nlinarith [shift_lower q D,axis_max h D,J_le_cost q,sq_nonneg (shift D q),sq_nonneg D.1]

theorem axis_norm (h : 0 < J q) (D : Momentum) : √(J q) * ‖D‖ ≤ ‖axisMap q D‖ := by
  have hr := sqrt_pos.mpr h
  rw [Prod.norm_def D,mul_max_of_nonneg _ _ hr.le,Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le
  · refine le_trans ?_ (dx_le (axisMap q D))
    simp only [axisMap,abs_div,abs_of_pos hr]
    rw [le_div_iff₀ hr]
    rw [mul_right_comm,←sq,sq_sqrt h.le]
    exact mul_le_of_le_one_left (abs_nonneg D.1) (J_le q)
  · simpa only [axisMap,abs_mul,abs_of_pos hr] using dy_le (axisMap q D)

theorem axis_decay (h : 0 < J q) (D : Momentum) :
    √(J q)*(1+‖D‖) ≤ 2*√(1+‖axisMap q D‖^2) := by
  have h₁ : 1 ≤ √(1+‖axisMap q D‖^2) := le_sqrt_of_sq_le (by nlinarith)
  have h₂ : ‖axisMap q D‖ ≤ √(1+‖axisMap q D‖^2) := le_sqrt_of_sq_le (by linarith)
  linarith [axis_norm h D,sqrt_le_one.mpr (J_le q)]

def decay (D : Momentum) := √(1+‖D‖^2) / (1+‖D‖^2)^2

theorem decay_pos (D : Momentum) : 0 < decay D := by unfold decay; positivity
theorem decay_le (D : Momentum) : decay D ≤ 1 := by
  have h₁ : 1 ≤ 1+‖D‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [decay,div_le_one (by positivity),sqrt_le_left (by positivity)]
  exact (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)).trans (le_self_pow₀ (one_le_pow₀ h₁) (by decide))

theorem decay_integrable : Integrable decay := by
  have := plane_haar
  have h := integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := 𝕍)
    (r := 3) (by norm_num [Momentum,Module.finrank_prod])
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hx : 0 < 1+‖x‖^2 := by positivity
  dsimp [decay]
  rw [show -(3:ℝ)/2 = 1/2 + (-2) by norm_num,rpow_add hx,←sqrt_eq_rpow,
    rpow_neg hx.le,rpow_two,div_eq_mul_inv]

theorem nRow_square (h : 0 < J q) (D : Momentum) :
    J q * (1+‖axisMap q D‖^2)^2 * nRow D q ^ 2 ≤ 36864 := by
  have hc := h.trans_le (J_le_cost q)
  have hn := n_nonneg D hc
  have hd := delta_lower h D
  have hnd := (le_div_iff₀ (delta_pos D hc)).mp (n_le_delta D hc)
  have hz := calc
    J q * (1+‖axisMap q D‖^2) * nRow D q ≤ 12*delta D q * nRow D q :=
      mul_le_mul_of_nonneg_right hd hn
    _ ≤ 12*π*√(cost q) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow,mul_pow,mul_pow (12*π),sq_sqrt hc.le] at hs
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((J q)^2 * (1+‖axisMap q D‖^2)^2) * nRow D q ^ 2 := by ring
    _ ≤ _ := hs
    _ = (12*π)^2 * (4*π) * J q := by rw [cost]; ring
    _ ≤ J q * 36864 := by
      rw [mul_comm (J q)]
      have hp := pi_lt_four.le
      calc
        _ ≤ (12*(4:ℝ))^2 * (4*4) * J q := by gcongr
        _ = _ := by ring

theorem nRow_decay (h : 0 < J q) (D : Momentum) :
    (1+‖D‖) * (tilt q)^2 * (nRow D q)^2 ≤ 73728 * decay (axisMap q D) := by
  have hb := mul_le_mul (nRow_square h D) (axis_decay h D) (by positivity) (by norm_num)
  rw [tilt_sq h,decay,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end LZ
end Moat
