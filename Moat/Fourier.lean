module

public import Moat.Model
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Module

/-! # Finite Fourier normalization and exact dispersion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset AddChar ZMod
open scoped ComplexConjugate InnerProductSpace

open scoped Real

variable {L : ℕ} [NeZero L]

def angle (k : ZMod L) : ℝ := 2 * π * (k.val / (L : ℝ))

def momentum (k : Site L) : Momentum := (angle k.1, angle k.2)

def phase (k x : Site L) : ℂ := stdAddChar (k.1*x.1 + k.2*x.2)

def plane (k x : Site L) : ℂ := phase k x / (L : ℂ)

theorem phase_comm (k x : Site L) : phase k x = phase x k := by
  simp only [phase, mul_comm]

theorem plane_comm (k x : Site L) : plane k x = plane x k := by
  rw [plane, plane, phase_comm]

theorem phase_add (k x y : Site L) : phase k (x+y) = phase k x * phase k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, ← map_add_eq_mul]
  congr 1
  abel

@[simp] theorem phase_neg (k x : Site L) : phase k (-x) = conj (phase k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, map_neg_eq_conj]

@[simp] theorem phase_norm (k x : Site L) : ‖phase k x‖ = 1 := by
  simp [phase, stdAddChar_apply]

theorem plane_norm (k x : Site L) : ‖plane k x‖ = (L : ℝ)⁻¹ := by
  simp [plane]

theorem phase_step (k : Site L) :
    (phase k (ex L)).re = Real.cos (angle k.1) ∧
    (phase k (ey L)).re = Real.cos (angle k.2) := by
  have h (j : ZMod L) : (stdAddChar j).re = Real.cos (angle j) := by
    rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re _
  simp [phase, ex, ey, h]

theorem phase_symbol (k : Site L) :
    (1/2 : ℂ) * (phase k (ex L) + conj (phase k (ex L)) +
      phase k (ey L) + conj (phase k (ey L))) - 1 = (g (momentum k) : ℂ) := by
  rw [add_assoc (_ + _), Complex.add_conj, Complex.add_conj, (phase_step k).1,
      (phase_step k).2]
  unfold g momentum
  push_cast
  ring

theorem char_sum (t : ZMod L) :
    ∑ i, stdAddChar (t * i) = if t = 0 then (L : ℂ) else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar L h)

theorem phase_sum (x : Site L) :
    ∑ k : Site L, phase x k = if x = 0 then (L : ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [phase, map_add_eq_mul, ← Fintype.sum_mul_sum, char_sum]
  have h : x = 0 ↔ x.1 = 0 ∧ x.2 = 0 := Prod.ext_iff
  by_cases hx : x.1 = 0 <;> by_cases hy : x.2 = 0 <;> simp [h,hx,hy,sq]

theorem plane_orth (x y : Site L) :
    ∑ k : Site L, plane k x * conj (plane k y) = if x = y then (1 : ℂ) else 0 := by
  have he (k : Site L) : plane k x * conj (plane k y) =
      phase (x-y) k / (L : ℂ)^2 := by
    rw [phase_comm (x-y), sub_eq_add_neg, phase_add, phase_neg]
    simp only [plane, map_div₀, map_natCast]
    ring
  simp_rw [he]
  rw [← sum_div, phase_sum]
  by_cases heq : x = y <;> simp [sub_eq_zero, heq, NeZero.ne L]

theorem plane_orth' (k l : Site L) :
    ∑ x : Site L, plane k x * conj (plane l x) = if k = l then (1 : ℂ) else 0 := by
  simp_rw [plane_comm k, plane_comm l]
  exact plane_orth k l

section Transform
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def fourier (v : Site L → E) (k : Site L) := ∑ x, conj (plane k x) • v x

theorem synthesis (v : Site L → E) (x : Site L) :
    ∑ k, plane k x • fourier v k = v x := by
  simp only [fourier, smul_sum, smul_smul]
  rw [sum_comm]
  simp [← sum_smul, plane_orth, ite_smul]

theorem fourier_shift (v : Site L → E) (k d : Site L) :
    fourier (fun x => v (x+d)) k = phase k d • fourier v k := by
  simp only [fourier, smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun x => ?_)
  change conj (plane k x) • v (x+d) = (phase k d * conj (plane k (x+d))) • v (x+d)
  have h : plane k x = plane k (x+d) * conj (phase k d) := by
    have e : x = x+d + -d := by abel
    conv => lhs; rw [e]
    rw [plane, phase_add, phase_neg, plane]
    ring
  rw [h, map_mul, starRingEnd_self_apply, mul_comm]

theorem fourier_stencil (v : Site L → E) (k : Site L) :
    fourier (stencil v) k = (g (momentum k) : ℂ) • fourier v k := by
  have h : fourier (stencil v) k =
      (1/2 : ℂ) • (fourier (fun x => v (x+ex L)) k + fourier (fun x => v (x+ -ex L)) k +
      fourier (fun x => v (x+ey L)) k + fourier (fun x => v (x+ -ey L)) k) - fourier v k := by
    simp only [fourier, stencil, sub_eq_add_neg, smul_add, smul_neg, sum_add_distrib,
      sum_neg_distrib, smul_sum, smul_comm (1/2 : ℂ)]
  rw [h, fourier_shift, fourier_shift, fourier_shift, fourier_shift, phase_neg, phase_neg,
    ← phase_symbol]
  module

end Transform

theorem parseval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Site L → E) : ∑ k, ‖fourier v k‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h : ∑ k, ⟪fourier v k, fourier v k⟫_ℂ = ∑ x, ⟪v x, v x⟫_ℂ := by
    calc
      _ = ∑ k, ∑ x, ⟪v x, plane k x • fourier v k⟫_ℂ := by
        apply sum_congr rfl
        intro k _
        conv => lhs; lhs; rw [fourier]
        simp only [sum_inner, inner_smul_left, starRingEnd_self_apply, inner_smul_right]
      _ = _ := by rw [sum_comm]; simp_rw [← inner_sum, synthesis]
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.coe_algebraMap] using h

def mode (k : Site L) : Module.End ℂ (Wave (Site L)) := fourier ann k

theorem mode_apply (k : Site L) (ψ : Wave (Site L)) :
    mode k ψ = fourier (fun x => ann x ψ) k := by simp [mode, fourier, LinearMap.sum_apply]

theorem mode_mass {N : ℕ} {u : Repulsion} {ψ : Wave (Site L)} (h : State u N ψ) :
    ∑ k, ‖mode k ψ‖ ^ 2 = (N : ℝ) := by
  simp_rw [mode_apply]
  rw [parseval,h.mass]

theorem kinetic_eq (ψ : Wave (Site L)) :
    kinetic ψ = ∑ k, g (momentum k) ^ 2 * ‖mode k ψ‖ ^ 2 := by
  unfold kinetic
  simp_rw [ga_apply, mode_apply]
  rw [← parseval (stencil (fun i => ann i ψ))]
  simp [fourier_stencil, norm_smul, mul_pow]

theorem pair_formula (ψ : Wave (Site L)) :
    pairs ψ = ∑ m ∈ ψ.support,
      (∑ x, (m x : ℝ) * (m x - 1 : ℝ)) * ‖ψ m‖ ^ 2 := by
  unfold pairs
  simp_rw [double_norm_sq]
  rw [sum_comm]
  simp_rw [sum_mul]

theorem hamiltonian (γ : ℝ) (u : Repulsion) (ψ : Wave (Site L)) :
    γ * form u ψ = (∑ k, dispersion γ (momentum k) * ‖mode k ψ‖ ^ 2) +
      (γ * u.strength / 2) * ∑ m ∈ ψ.support,
        (∑ x, (m x : ℝ) * (m x - 1 : ℝ)) * ‖ψ m‖ ^ 2 := by
  rw [form, kinetic_eq, pair_formula, mul_add, mul_sum]
  simp only [dispersion, mul_assoc, mul_div_assoc]

theorem g_sq_le_nine (q : Momentum) : g q ^ 2 ≤ 9 := by
  have h : -3 ≤ g q := by
    unfold g
    linarith [Real.neg_one_le_cos q.1, Real.neg_one_le_cos q.2]
  have k : g q ≤ 1 := by
    unfold g
    linarith [Real.cos_le_one q.1, Real.cos_le_one q.2]
  nlinarith

theorem State.kinetic_le {N : ℕ} {u : Repulsion} {ψ : Wave (Site L)} (h : State u N ψ) :
    kinetic ψ ≤ 9 * N := by
  rw [kinetic_eq, ← mode_mass h, mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (g_sq_le_nine _) (sq_nonneg _)

theorem ground_le_nine (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) (hn : N ≤ L^2) :
    ground u L N ≤ 9 * N := by
  obtain ⟨ψ,h⟩ := exists_hard_state (Site L) N (by simpa only [card_site] using hn)
  exact (trial ⟨h.fixed,h.fits.of_hard u,h.unit⟩).trans (by rw [h.fits.form]; exact h.kinetic_le)

theorem box_le_nine (u : Repulsion) (L N : ℕ) (hn : N ≤ L^2) :
    box u L N ≤ 9 * density L N := by
  by_cases h : L = 0
  · simp [box,h,density,volume]
  · have : NeZero L := ⟨h⟩
    rw [box_val, density, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ground_le_nine u L N hn) (volume_pos L).le

end Moat
