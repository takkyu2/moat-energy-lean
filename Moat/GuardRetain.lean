module

public import Moat.GuardCore

/-! # Capturing a local occupation in the presence of overlapping modes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


theorem small_error {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x*y) :
    z ≤ x/8 + 2*y := by
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [h,sq_nonneg (x/8-2*y)]

theorem first_loss (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    (⟪(a:ℂ) • core f G ha ψ, lower f (seed f ha ψ)⟫_ℂ).re ≤
      ‖lower f ψ‖^2/8 + 2*(a*‖ψ‖^2) := by
  refine small_error (sq_nonneg _) (by positivity) ?_
  have hh := (Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm ((a:ℂ) • core f G ha ψ) (lower f (seed f ha ψ)))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,mul_pow] at he
  refine he.trans ?_
  rw [mul_comm _ (‖lower f (seed f ha ψ)‖^2),sq a,mul_assoc]
  exact mul_le_mul (seed_lower ha f ψ) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mass_nonneg ..)).trans (charged hf G ha ψ)) ha.le)
    (by positivity) (sq_nonneg _)

theorem rest_loss (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    (⟪occ G (core f G ha ψ),lower f (seed f ha ψ)⟫_ℂ).re ≤
      ‖lower f ψ‖^2/8 + 2*localMass G (seed f ha ψ) := by
  refine small_error (sq_nonneg _) (mass_nonneg ..) ?_
  rw [occ_left]
  simp only [lower_comm _ f (seed f ha ψ),←raise_adj f,Complex.re_sum]
  exact (re_sum_bound ..).trans
    (mul_le_mul_of_nonneg_right (lifted_bound hf ha G ψ) (mass_nonneg ..))

theorem account (f : X → ℂ) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    lower f (seed f ha ψ - readout f G ha ψ) =
      (a:ℂ) • core f G ha ψ + occ G (core f G ha ψ) -
        (weight f:ℂ) • core f G ha ψ := by
  rw [map_sub,readout,LinearMap.comp_apply,lower_raise,←core_eq f G ha ψ,
    denom_apply,occ_apply,Fintype.sum_option,occ_apply,overlap_self]
  simp only [modes]
  abel

theorem missing_population (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    (⟪seed f ha ψ-readout f G ha ψ, pop f (seed f ha ψ)⟫_ℂ).re ≤
      ‖lower f ψ‖^2/4 + 2*(a*‖ψ‖^2) + 2*localMass G (seed f ha ψ) := by
  rw [pop_value,←lower_adj,account,inner_sub_left,inner_add_left,inner_smul_left (r:=(weight f:ℂ)),Complex.conj_ofReal,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul]
  have he := balance f G ha ψ
  rw [readout,LinearMap.comp_apply,raise_adj] at he
  linarith only [first_loss hf ha G ψ,rest_loss hf ha G ψ,mul_nonneg (weight_nonneg f)
    (show 0 ≤ (⟪core f G ha ψ,lower f (seed f ha ψ)⟫_ℂ).re by
      rw [←he];have := mass_nonneg G (core f G ha ψ);positivity)]

theorem capture_seed (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    ‖lower f ψ‖^2 ≤ 4*(⟪readout f G ha ψ,lower f (lower f ψ)⟫_ℂ).re +
      28*a*‖ψ‖^2 + 8*localMass G (seed f ha ψ) := by
  have hp : (⟪seed f ha ψ - readout f G ha ψ,seed f ha ψ⟫_ℂ).re ≤ ‖ψ‖^2 := by
    rw [inner_sub_left,Complex.sub_re,inner_norm_sq,←balance]
    exact (sub_le_self _ (by have := mass_nonneg G (core f G ha ψ);positivity)).trans
      (seed_bound hf ha ψ)
  have h : (⟪seed f ha ψ - readout f G ha ψ,lower f (lower f ψ)⟫_ℂ).re ≤
      ‖lower f ψ‖^2/4 + 5*a*‖ψ‖^2 + 2*localMass G (seed f ha ψ) := by
    rw [seed_identity f ha ψ,inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
    refine (add_le_add (missing_population hf ha G ψ) (mul_le_mul_of_nonneg_left hp
      (by have := weight_nonneg f;positivity))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg ‖ψ‖)]
  rw [inner_sub_left,Complex.sub_re] at h
  linarith only [h,seed_capture hf ha ψ]

def penalty (f : X → ℂ) (G : I → X → ℂ) (a : ℝ) :=
  ∑ i, ‖overlap (G i) f‖^2/a

theorem capture (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    ‖lower f ψ‖^2 ≤ 4*(⟪readout f G ha ψ,lower f (lower f ψ)⟫_ℂ).re +
      (28*a + 16*penalty f G a)*‖ψ‖^2 + 16*localMass G ψ := by
  have he := sum_le_sum (s:=univ) fun i _ => through hf ha (G i) ψ
  rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum] at he
  refine (capture_seed hf ha G ψ).trans ?_
  unfold localMass penalty
  linarith only [he]

end Guard
end Moat
