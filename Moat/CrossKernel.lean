module

public import Moat.Marks

/-! # Normal ordering after a spatial kernel is inserted
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]

def output (g : A → I → X → ℂ) (v : A → I → Wave X) (x : A) :=
  ∑ i, raise (g x i) (v x i)

def comm (g : A → I → X → ℂ) (v : A → I → Wave X) (x y : A) : ℂ :=
  ∑ i, ∑ j, overlap (g x i) (g y j) * ⟪v x i,v y j⟫_ℂ

def exchange (g : A → I → X → ℂ) (v : A → I → Wave X) (x y : A) : ℂ :=
  ∑ i, ∑ j, ⟪lower (g y j) (v x i),lower (g x i) (v y j)⟫_ℂ

def Coupling (K : A → A → ℂ) (D : ℝ) : Prop :=
  (∀ x y, ‖K x y‖ = ‖K y x‖) ∧ (∀ y, ∑ x, ‖K x y‖ ≤ D)

variable {g : A → I → X → ℂ} {K : A → A → ℂ}
    {T : A → I → Module.End ℂ (Wave X)} {D : ℝ}

omit [Fintype A] in
theorem output_inner (g : A → I → X → ℂ) (v : A → I → Wave X) (x y : A) :
    ⟪output g v x,output g v y⟫_ℂ = comm g v x y + exchange g v x y := by
  rw [output,output,sum_inner]
  simp only [inner_sum,raise_adj,lower_raise,inner_add_right,inner_smul_right]
  simp only [←lower_adj,sum_add_distrib,comm,exchange]
  rw [add_comm]

omit [NeZero L] [Fintype A] in
theorem exchange_bound (g : A → I → X → ℂ) (v : A → I → Wave X) (x y : A) (c : ℂ) :
    2 * (c * exchange g v x y).re ≤ ‖c‖ *
      ((∑ i, ∑ j, ‖lower (g y j) (v x i)‖^2) +
       (∑ i, ∑ j, ‖lower (g x j) (v y i)‖^2)) := by
  conv => rhs;arg 2; arg 2;rw [sum_comm]
  simp only [exchange,mul_sum,Complex.re_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have he := Complex.re_le_norm
    (c * ⟪lower (g y j) (v x i),lower (g x i) (v y j)⟫_ℂ)
  rw [norm_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (norm_inner_le_norm _ _) (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith only [sq_nonneg (‖lower (g y j) (v x i)‖-‖lower (g x i) (v y j)‖)]) (norm_nonneg _)

def Safe (T : A → I → Module.End ℂ (Wave X)) (g : A → I → X → ℂ) : Prop :=
  (∀ x φ, ∑ i, ‖T x i φ‖^2 ≤ ‖φ‖^2) ∧ ∀ x i y j φ,
    lower (g y j) (T x i φ) = T x i (lower (g y j) φ)

theorem exchange_le (h : Safe T g) (K : A → A → ℂ) (hK : Coupling K D) (ψ : Wave X) :
    ∑ x, ∑ y, (K x y * exchange g (fun x i => T x i ψ) x y).re ≤
      D * ∑ y, ∑ j, ‖lower (g y j) ψ‖^2 := by
  have he (x y : A) :
      ∑ i, ∑ j, ‖lower (g y j) (T x i ψ)‖^2 ≤ ∑ j, ‖lower (g y j) ψ‖^2 := by
    rw [sum_comm]
    simp only [h.2]
    exact sum_le_sum fun j _ => h.1 x _
  refine le_trans (diagonal _ (fun x y => ‖K x y‖ * ∑ j, ‖lower (g y j) ψ‖^2) ?_) ?_
  · intro x y
    rw [hK.1 y x,←mul_add]
    exact (exchange_bound g (fun x i => T x i ψ) x y (K x y)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (he x y) (he y x)) (norm_nonneg _))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (hK.2 y) (sum_nonneg fun _ _ => sq_nonneg _)

def energyForm (K : A → A → ℂ) (b : A → Wave X) :=
  ∑ x, ∑ y, (K x y * ⟪b x,b y⟫_ℂ).re

def commForm (K : A → A → ℂ) (g : A → I → X → ℂ) (v : A → I → Wave X) :=
  ∑ x, ∑ y, (K x y * comm g v x y).re

theorem normal_order (h : Safe T g) (hK : Coupling K D) (ψ : Wave X) :
    energyForm K (output g (fun x i => T x i ψ)) ≤
      commForm K g (fun x i => T x i ψ) + D * ∑ y, ∑ j, ‖lower (g y j) ψ‖^2 := by
  simp only [energyForm,output_inner,mul_add,Complex.add_re,sum_add_distrib,commForm]
  exact add_le_add le_rfl (exchange_le h K hK ψ)

end Localized
end Moat
