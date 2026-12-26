module

public import Moat.TrioGroup

/-! # A symmetric count on pairs of cell centers before Cauchy–Schwarz
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Trio
open Moat.Lens
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : Site L → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {Z : Finset (Site L)} {v : Site L → E} {ρ : Site L → ℝ} {A M D : ℝ}


def degree {B : Type} [Fintype B] (R : B → B → Prop) (D : ℝ) :=
  ∀ a, ((univ.filter (R a)).card:ℝ) ≤ D

theorem sum_row {R : I → I → Prop} (h : degree R D) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ a, ∑ b, (if R a b then x a else 0) ≤ D * ∑ a, x a := by
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h a) (hx a)

theorem edges {R : I → I → Prop} (h : degree R D) (hs : ∀ a b, R a b ↔ R b a)
    (x y : I → F) (d : ℂ) :
    ∑ a, ∑ b, (if R a b then (d*⟪x a,y b⟫_ℂ).re else 0) ≤
      ‖d‖ * (D/2 * (∑ i, ‖x i‖^2 + ∑ i, ‖y i‖^2)) := by
  let u (a b : I) := if R a b then ‖x a‖^2 else 0
  let v (a b : I) := if R a b then ‖y a‖^2 else 0
  have he (a b : I) :
      2*(if R a b then (d*⟪x a,y b⟫_ℂ).re else 0) ≤ ‖d‖ * (u a b + v b a) := by
    by_cases hh : R a b
    · simp only [u,v,ite_eq_left hh,ite_eq_left ((hs a b).mp hh)]
      have hn := Complex.re_le_norm (d*⟪x a,y b⟫_ℂ)
      rw [norm_mul] at hn
      linarith only [hn,mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℂ) (x a) (y b))
        (norm_nonneg d),mul_nonneg (norm_nonneg d) (sq_nonneg (‖x a‖-‖y b‖))]
    simp [u,v,hh,mt (hs a b).mpr hh]
  have hw := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => he a b
  simp only [←mul_sum,sum_add_distrib] at hw
  have hv : ∑ a, ∑ b, v b a ≤ D * ∑ a, ‖y a‖^2 := by
    rw [sum_comm]
    exact sum_row h _ (fun _ => sq_nonneg _)
  have hu : ∑ a, ∑ b, u a b ≤ D * ∑ a, ‖x a‖^2 := sum_row h _ (fun _ => sq_nonneg _)
  linarith only [hw,mul_le_mul_of_nonneg_left (add_le_add hu hv) (norm_nonneg d)]

end Trio
end Moat
