module

public import Moat.GuardCore

/-! # Creation of a weighted pair with a single occupation budget
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


def trace (G : I → X → ℂ) := ∑ i, weight (G i)

theorem trace_nonneg (G : I → X → ℂ) : 0 ≤ trace G :=
  sum_nonneg fun _ _ => weight_nonneg _

theorem trace_gram (G : I → X → ℂ) (v : I → Wave X) :
    ∑ i, ∑ j, (overlap (G i) (G j) * ⟪v i,v j⟫_ℂ).re ≤
      trace G * ∑ i, ‖v i‖^2 := by
  refine le_trans (diagonal _ (fun i j => weight (G i) * ‖v j‖^2) ?_) ?_
  · intro i j
    have he := Complex.re_le_norm (overlap (G i) (G j)*⟪v i,v j⟫_ℂ)
    rw [norm_mul] at he
    have hh := he.trans (mul_le_mul (Moat.overlap_le ..) (norm_inner_le_norm ..)
      (norm_nonneg _) (by positivity))
    have ht := sq_nonneg (√(weight (G i))*‖v j‖ - √(weight (G j))*‖v i‖)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt (weight_nonneg _),sq_sqrt (weight_nonneg _)] at ht
    linarith only [hh,ht]
  simp only [trace,←mul_sum,←sum_mul,le_refl]

theorem overlap_sq (f z : X → ℂ) : ‖overlap f z‖^2 ≤ weight f * weight z := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (Moat.overlap_le ..) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt (weight_nonneg _),sq_sqrt (weight_nonneg _)]

theorem crossed (f z : X → ℂ) (ψ : Wave X) :
    ‖lower z (raise f ψ)‖^2 ≤
      2*‖lower z (lower f ψ)‖^2 + 2*weight f*‖lower z ψ‖^2 +
       2*weight f*weight z*‖ψ‖^2 := by
  rw [lower_raise]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  have hh (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a-b)]
  refine (hh ..).trans ?_
  rw [raise_norm_sq,lower_comm f z,norm_smul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (overlap_sq z f) (sq_nonneg ‖ψ‖)]

def twice (G : I → X → ℂ) (ψ : Wave X) :=
  ∑ i, ∑ j, ‖lower (G j) (lower (G i) ψ)‖^2

theorem twice_nonneg (G : I → X → ℂ) (ψ : Wave X) : 0 ≤ twice G ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def pairs (G : I → X → ℂ) (c : I → ℂ) (ψ : Wave X) :=
  ∑ i, c i • raise (G i) (raise (G i) ψ)

theorem first_part {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (G : I → X → ℂ) (ψ : Wave X) :
    ∑ i, ‖c i • raise (G i) ψ‖^2 ≤ localMass G ψ + trace G * ‖ψ‖^2 := by
  rw [localMass,trace,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←raise_norm_sq,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hc i)) 2

theorem second_part {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (G : I → X → ℂ) (ψ : Wave X) :
    ∑ i, ∑ j, ‖lower (G j) (c i • raise (G i) ψ)‖^2 ≤
      2*twice G ψ + 2*trace G*localMass G ψ + 2*(trace G)^2*‖ψ‖^2 := by
  refine le_trans (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ)
    fun j _ => le_trans ?_ (crossed (G i) (G j) ψ)) ?_
  · rw [map_smul,norm_smul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hc i)) 2
  simp only [localMass,twice,trace,sum_add_distrib,←mul_sum,←sum_mul]
  exact le_of_eq (by ring)

theorem pairs_bound {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (G : I → X → ℂ) (ψ : Wave X) :
    ‖pairs G c ψ‖^2 ≤
      2*twice G ψ + 3*trace G*localMass G ψ + 3*(trace G)^2*‖ψ‖^2 := by
  have he := create G (fun i => c i • raise (G i) ψ)
  simp only [map_smul] at he
  unfold pairs
  rw [he]
  have hn := normal G (fun i => c i • raise (G i) ψ)
  simp only [map_smul] at hn
  have hr := second_part hc G ψ
  simp only [map_smul] at hr
  refine (add_le_add ((trace_gram ..).trans (mul_le_mul_of_nonneg_left
    (first_part hc G ψ) (trace_nonneg G))) (hn.trans hr)).trans_eq ?_
  ring

end Guard
end Moat
