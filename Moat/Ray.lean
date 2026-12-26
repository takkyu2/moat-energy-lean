module

public import Moat.MirrorBound

/-! # Averaging a Fourier multiplier by a momentum displacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}


def hat (h : Site L → ℝ) (z : Site L) := fourier (fun k => (h k : ℂ)) z

theorem even (h : Site L → ℝ) (z : Site L) : hat h (-z) = conj (hat h z) := by
  simp only [hat,fourier,smul_eq_mul,map_sum,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  exact sum_congr rfl fun k _ => by
    rw [plane_comm (-z),plane_comm z,plane,plane,phase_neg,map_div₀,
      starRingEnd_self_apply,map_natCast]

theorem norm_hat (h : Site L → ℝ) : ∑ z, ‖hat h z‖^2 = area h := by
  simpa only [hat,area,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    parseval (fun k => (h k : ℂ))

def kernel (p h : Site L → ℝ) (z : Site L) := hat p z * hat h (-z)

theorem kernel_le (p h : Site L → ℝ) :
    ∑ z, ‖kernel p h z‖ ≤ √(area p) * √(area h) := by
  simp only [kernel,norm_mul,even,Complex.norm_conj]
  refine (sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [norm_hat,norm_hat]

theorem two_planes (k x y : Site L) :
    plane k x * conj (plane k y) = conj (plane (-(x-y)) k) * conj ((L:ℂ)⁻¹) := by
  rw [plane_comm (-(x-y)),plane,plane,plane,phase_neg,sub_eq_add_neg,phase_add,phase_neg]
  simp only [map_div₀,map_mul,map_inv₀,map_natCast,starRingEnd_self_apply]
  ring

theorem translate (h : Site L → ℝ) (t x y : Site L) :
    (∑ k, (h (k+t):ℂ) * (plane k x * conj (plane k y))) =
      conj (plane (x-y) t) * hat h (-(x-y)) := by
  simp_rw [two_planes,←mul_assoc,←sum_mul,mul_comm (h _ : ℂ) (conj _)]
  rw [show (∑ k, conj (plane (-(x-y)) k) * (h (k+t):ℂ)) =
    fourier (fun k => (h (k+t):ℂ)) (-(x-y)) by simp only [fourier,smul_eq_mul],
    fourier_shift (fun k => (h k:ℂ)),smul_eq_mul,hat,phase_comm (-(x-y)),phase_neg,
    phase_comm t (x-y),plane,map_div₀,map_natCast,map_inv₀,map_natCast]
  ring

theorem extract (p h : Site L → ℝ) (x y : Site L) :
    (∑ t, (p t:ℂ) * ∑ k, (h (k+t):ℂ) * (plane k x * conj (plane k y))) =
      kernel p h (x-y) := by
  simp_rw [translate,← mul_assoc,← sum_mul]
  rw [kernel,hat,fourier]
  exact congrArg (· * _) (sum_congr rfl fun _ _ => mul_comm ..)

theorem collect {A B C D R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid R] (F : A → B → C → D → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s:=univ) (t:=univ) (f:=fun u : A × B => fun v : C × D => F u.1 u.2 v.1 v.2))

theorem average (p h : Site L → ℝ) (Q : Site L → Site L → ℂ) :
    (∑ t, p t * ∑ k, ∑ x, ∑ y, h (k+t) * (plane k x * conj (plane k y) * Q x y).re) =
      ∑ x, ∑ y, (kernel p h (x-y) * Q x y).re := by
  simp only [mul_sum]
  rw [collect]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← extract]
  simp only [mul_sum,sum_mul,mul_assoc,Complex.re_sum,Complex.re_ofReal_mul]

theorem pairing (p h : Site L → ℝ) (Q : Site L → Site L → ℂ)
    (ha : 0 ≤ a) (hQ : ∀ z, ∑ x, ‖Q x (x-z)‖ ≤ a) :
    (∑ t, p t * ∑ k, ∑ x, ∑ y, h (k+t) * (plane k x * conj (plane k y) * Q x y).re) ≤
      √(area p) * √(area h) * a := by
  rw [average]
  have he (x : Site L) :
      (∑ y, (kernel p h (x-y) * Q x y).re) =
      ∑ z, (kernel p h z * Q x (x-z)).re := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    simp
  simp_rw [he]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kernel_le p h) ha)
  rw [sum_mul]
  refine sum_le_sum fun z _ => le_trans ?_ (mul_le_mul_of_nonneg_left (hQ z) (norm_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun x _ => (Complex.re_le_norm _).trans_eq (norm_mul ..)

end Ray
end Moat
