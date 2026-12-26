module

public import Moat.RayRank

/-! # First kinetic channel with a finite-volume commutator coefficient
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

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}


variable {μ : Site L → ℝ}

theorem mean_sq {D : Type} [Fintype D] {μ : D → ℝ} (hp : ∀ t, 0 ≤ μ t)
    (hm : ∑ t, μ t = 1) (v : D → ℝ) :
    (∑ t, μ t * v t)^2 ≤ ∑ t, μ t * (v t)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun t => √(μ t)) (fun t => √(μ t) * v t)
  simpa only [←mul_assoc,←sq,mul_pow,sq_sqrt (hp _),hm,one_mul] using he

theorem first (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b * ‖w‖)
    (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (e : Site L → ℝ) (H : J → Site L → ℝ) (ψ : Wave (Site L)) :
    (work r μ e f H A ψ)^2 ≤ budget r b μ f H A ψ * Spectral.mass ψ e := by
  rw [work_eq hr]
  refine (mean_sq hp hm _).trans ?_
  refine (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
    (re_sum_bound (create r f H A ψ t) (target I r e ψ)) (hp t))).trans ?_
  have he : ∑ k, ‖target I r e ψ k‖^2 = Spectral.mass ψ e := by
    simp only [target,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      preserve I hr,Spectral.mass]
  simp only [he,←mul_assoc,←sum_mul]
  exact mul_le_mul_of_nonneg_right (averaged hr hf ht hb hp hm H ψ) (Spectral.mass_nonneg _ _)

theorem normal_le (hh : ∀ i x, |H i x| ≤ a) (hg : ∀ i, √(area (H i)) ≤ c)
    (ha : 0 ≤ a) (μ : Site L → ℝ) :
    normalPrice μ H ≤ (Fintype.card J:ℝ)^2 * (√(area μ)*(a*c)) := by
  have hj : ∀ i j, √(area μ) * √(area (product (H i) (H j))) ≤ √(area μ)*(a*c) :=
    fun i j => mul_le_mul_of_nonneg_left
      ((norm_product (hh i) (H j)).trans (mul_le_mul_of_nonneg_left (hg j) ha)) (sqrt_nonneg _)
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hj i j).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc]

end Ray
end Moat
