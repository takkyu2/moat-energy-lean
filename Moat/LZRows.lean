module

public import Moat.LZMeasure
public import Moat.Omega
public import Mathlib.Tactic.GCongr

/-! # The denominators, positive K and bounds on the normal response (LZ2)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

variable {D q : Momentum}

def delta (D q : Momentum) := D.1^2/2 + (shift D q)^2/4 + cost q

theorem cost_le_delta (D q : Momentum) : cost q ≤ delta D q :=
  le_add_of_nonneg_left (by positivity)

theorem delta_pos (D : Momentum) (hc : 0 < cost q) : 0 < delta D q :=
  hc.trans_le (cost_le_delta D q)

theorem complete_square (D q : Momentum) (t : ℝ) :
    a₁ D q t = 2*((t + shift D q / 2)^2 + delta D q) := by
  unfold a₁ a₀ moved delta
  ring

theorem a₁_ge (D q : Momentum) (t : ℝ) : 2 * delta D q ≤ a₁ D q t := by
  rw [complete_square]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num)

theorem a₁_pos (D : Momentum) (hc : 0 < cost q) (t : ℝ) : 0 < a₁ D q t :=
  (mul_pos (by norm_num) (delta_pos D hc)).trans_le (a₁_ge D q t)

theorem Zsum_pos (D : Momentum) (hc : 0 < cost q) (t : ℝ) : 0 < Zsum D q t :=
  add_pos (radial_pos hc _) (radial_pos hc _)

theorem Zsum_le (D : Momentum) (hc : 0 < cost q) (t : ℝ) : Zsum D q t ≤ 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (radial_le_one hc _) (radial_le_one hc _)

theorem Zsum_integrable (D : Momentum) (hc : 0 < cost q) : Integrable (Zsum D q) :=
  (radial_integrable hc).add ((radial_integrable hc).comp_add_right (shift D q))

theorem Zsum_integral (D : Momentum) (hc : 0 < cost q) :
    (∫ t, Zsum D q t) = 2*π*√(cost q) := by
  unfold Zsum Z moved
  rw [integral_add (radial_integrable hc)
    ((radial_integrable hc).comp_add_right _),integral_add_right_eq_self,radial_integral hc]
  ring

theorem k_fun (D q : Momentum) : (fun t => 1/a₁ D q t) =
    fun t => (1 / ((t+shift D q/2)^2 + delta D q)) / 2 := by
  ext t
  rw [complete_square,mul_comm (2:ℝ),div_mul_eq_div_div]

theorem k_integrable (D : Momentum) (hc : 0 < cost q) :
    Integrable (fun t => 1 / a₁ D q t) := by
  rw [k_fun]
  exact ((resolvent_integrable (delta_pos D hc)).comp_add_right _).div_const _

theorem k_eval (D : Momentum) (hc : 0 < cost q) :
    kRow D q = π / √(delta D q) / 2 := by
  rw [kRow,k_fun,integral_div,
    integral_add_right_eq_self (fun t => 1/(t^2+delta D q)),resolvent_integral (delta_pos D hc)]

theorem k_pos (D : Momentum) (hc : 0 < cost q) : 0 < kRow D q := by
  rw [k_eval D hc]
  have := delta_pos D hc
  positivity

theorem k_le (D : Momentum) (hc : 0 < cost q) :
    kRow D q ≤ π / 2 * (√(cost q))⁻¹ := by
  rw [k_eval D hc,←div_eq_mul_inv,div_right_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt (cost_le_delta D q))

theorem n_integrable (D : Momentum) (hc : 0 < cost q) :
    Integrable (fun t => Zsum D q t / a₁ D q t) := by
  apply ((k_integrable D hc).const_mul 2).mono'
  · have hm : Measurable (fun t => Zsum D q t / a₁ D q t) := by
      unfold a₁ a₀ Zsum Z radial moved
      fun_prop
    exact hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (Zsum_pos D hc t) (a₁_pos D hc t)),
    ←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Zsum_le D hc t) (a₁_pos D hc t).le

theorem n_nonneg (D : Momentum) (hc : 0 < cost q) : 0 ≤ nRow D q :=
  integral_nonneg fun t => (div_pos (Zsum_pos D hc t) (a₁_pos D hc t)).le

theorem n_le_k (D : Momentum) (hc : 0 < cost q) : nRow D q ≤ 2 * kRow D q := by
  rw [kRow,←integral_const_mul]
  apply integral_mono (n_integrable D hc) ((k_integrable D hc).const_mul 2)
  intro t
  dsimp
  rw [←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Zsum_le D hc t) (a₁_pos D hc t).le

theorem n_le_delta (D : Momentum) (hc : 0 < cost q) :
    nRow D q ≤ π * √(cost q) / delta D q := by
  calc
    _ ≤ ∫ t, Zsum D q t / (2 * delta D q) := by
      apply integral_mono (n_integrable D hc) ((Zsum_integrable D hc).div_const _)
      intro t
      exact div_le_div_of_nonneg_left (Zsum_pos D hc t).le
        (mul_pos (by norm_num) (delta_pos D hc)) (a₁_ge D q t)
    _ = _ := by rw [integral_div,Zsum_integral D hc]; ring

theorem kRow_integrable (D : Momentum) : ArcIntegrable (kRow D) := by
  apply (invroot_integrable.const_mul (π/2)).dom
    (kRow_measurable.comp (measurable_const.prodMk measurable_id))
  intro e z hz
  dsimp only [Function.comp_apply,Function.uncurry,id]
  rw [abs_of_pos (k_pos D (cost_inside e z hz))]
  exact k_le D (cost_inside e z hz)

theorem nRow_integrable (D : Momentum) : ArcIntegrable (nRow D) := by
  apply ((kRow_integrable D).const_mul 2).dom
    (nRow_measurable.comp (measurable_const.prodMk measurable_id))
  intro e z hz
  dsimp only [Function.comp_apply,Function.uncurry,id]
  rw [abs_of_nonneg (n_nonneg D (cost_inside e z hz))]
  exact n_le_k D (cost_inside e z hz)

theorem K_pos (D : Momentum) : 0 < K D :=
  omega_pos (kRow_integrable D) fun e z hz => k_pos D (cost_inside e z hz)

theorem K_le (D : Momentum) : K D ≤ phaseI/2 := by
  have h := omega_mono (kRow_integrable D) (invroot_integrable.const_mul (π/2))
    (fun e z hz => k_le D (cost_inside e z hz))
  rw [omega_const_mul] at h
  rw [K,phaseI]
  linarith

theorem N_nonneg (D : Momentum) : 0 ≤ N D :=
  omega_nonneg fun e z hz => n_nonneg D (cost_inside e z hz)

theorem N_le (D : Momentum) : N D ≤ 2 * K D := by
  rw [K,←omega_const_mul]
  exact omega_mono (nRow_integrable D) ((kRow_integrable D).const_mul 2)
    (fun e z hz => n_le_k D (cost_inside e z hz))

theorem dStar_bounds (D : Momentum) : -2 ≤ dStar D ∧ dStar D ≤ 0 := by
  refine ⟨(le_div_iff₀ (K_pos D)).mpr ?_,div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (N_nonneg D)) (K_pos D).le⟩
  rw [neg_mul]
  exact neg_le_neg (N_le D)

theorem lz2 : Spec.LZ2 := by
  intro D
  refine ⟨?_,kRow_integrable D,nRow_integrable D,K_pos D,dStar_bounds D⟩
  intro q _ h
  have hc : 0 < cost q := mul_pos (by positivity) h
  exact ⟨k_integrable D hc,n_integrable D hc⟩

end LZ
end Moat
