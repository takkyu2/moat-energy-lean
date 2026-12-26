module

public import Moat.GuardScale

/-! # The normal term in a spatially averaged creation operator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


def commBill (K : I → ℝ) (H : I → X → ℂ) (v : I → Wave X) :=
  ∑ i, ∑ j, (overlap (H i) (H j) * ⟪(K i:ℂ) • v i, (K j:ℂ) • v j⟫_ℂ).re

theorem weighted_create (K : I → ℝ) (H : I → X → ℂ) (v : I → Wave X) :
    ‖∑ i, (K i:ℂ) • raise (H i) (v i)‖^2 ≤
      commBill K H v +
        ∑ i, ∑ j, |K i| * |K j| * ‖lower (H j) (v i)‖^2 := by
  have he := create H (fun i => (K i:ℂ) • v i)
  simp only [map_smul] at he
  rw [he]
  apply add_le_add le_rfl
  refine diagonal _ _ ?_
  intro i j
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm
    ((K i:ℂ) • lower (H j) (v i)) ((K j:ℂ) • lower (H i) (v j)))
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at he
  linarith only [he,mul_nonneg (mul_nonneg (abs_nonneg (K i)) (abs_nonneg (K j)))
    (sq_nonneg (‖lower (H j) (v i)‖ - ‖lower (H i) (v j)‖))]

def Shield (K A : I → ℝ) (M : I → I → ℝ) :=
  (∀ i, 0 ≤ A i) ∧ ∀ i j, |K i| * |K j| ≤ A i * |M i j|

variable {J : Type} [Fintype J]

def profile (F : I → X → ℂ) (B : I → J → X → ℂ) (ha : 0 < a) (ψ : Wave X) :=
  fun i => core (F i) (B i) ha ψ

theorem covered {F H : I → X → ℂ} {B : I → J → X → ℂ}
    {K A : I → ℝ} {M : I → I → ℝ} (hK : Shield K A M)
    (ha : 0 < a) (hb : 0 < b) (hf : ∀ i, weight (F i) ≤ a)
    (h : ∀ i, Included (list b (M i) H) (B i)) (ψ : Wave X) :
    ‖∑ i, (K i:ℂ) • raise (H i) (profile F B ha ψ i)‖^2 ≤
      commBill K H (profile F B ha ψ) + ((∑ i, A i)/b^2)*‖ψ‖^2 := by
  refine (weighted_create ..).trans (add_le_add le_rfl ?_)
  rw [sum_div,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hh := (le_add_of_nonneg_left (by positivity)).trans
    ((h i).core_bound (hf i) ha ψ)
  rw [list_mass] at hh
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hK.2 i j)
    (sq_nonneg ‖lower (H j) (profile F B ha ψ i)‖)).trans ?_
  simp only [mul_assoc,←mul_sum,profile]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (hK.1 i)]

omit [Fintype I] in
theorem pointwise {F : I → X → ℂ} {B : I → J → X → ℂ}
    (ha : 0 < a) (hf : ∀ i, weight (F i) ≤ a) (ψ : Wave X) (i : I) :
    ‖profile F B ha ψ i‖^2 ≤ ‖ψ‖^2/a :=
  (le_div_iff₀' ha).mpr ((le_add_of_nonneg_right (mass_nonneg ..)).trans
    (charged (hf i) (B i) ha ψ))

end Guard
end Moat
