module

public import Moat.FinitePart

/-! # Trigonometrical coordinates centered at half of the pair momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

def px (q : Momentum) := (π/2-q.1)/2
def py (q : Momentum) := -q.2/2

def A (q : Momentum) := cos (px q)
def a (q : Momentum) := sin (px q)
def B (q : Momentum) := cos (py q)
def b (q : Momentum) := sin (py q)

def X (q k : Momentum) := cos (k.1-px q)
def U (q k : Momentum) := sin (k.1-px q)
def Y (q k : Momentum) := cos (k.2-py q)
def V (q k : Momentum) := sin (k.2-py q)

variable {q k : Momentum} {s : ℝ}

theorem half_principal {t : ℝ} (ht : |t| ≤ π) (hc : 0 ≤ cos t) : |t| ≤ π/2 := by
  rw [←arccos_cos (abs_nonneg _) ht,cos_abs,←arccos_zero]
  exact arccos_le_arccos hc

theorem principal (hq : q ∈ curve) : |q.1| ≤ π/2 ∧ |q.2| ≤ π/2 :=
  ⟨half_principal hq.1 (coords_of_point hq).1,
    half_principal hq.2.1 (coords_of_point hq).2.1⟩

theorem hpx (hq : q ∈ curve) : 0 ≤ px q ∧ px q ≤ π/2 := by
  obtain ⟨h,g⟩ := abs_le.mp (principal hq).1
  unfold px
  constructor <;> linarith

theorem A_nonneg (hq : q ∈ curve) : 0 ≤ A q :=
  cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (hpx hq).1,(hpx hq).2⟩

theorem a_nonneg (hq : q ∈ curve) : 0 ≤ a q :=
  sin_nonneg_of_mem_Icc ⟨(hpx hq).1,(hpx hq).2.trans (by linarith [pi_pos])⟩

theorem a_circle (q : Momentum) : a q ^ 2 + A q ^ 2 = 1 := sin_sq_add_cos_sq _
theorem b_circle (q : Momentum) : b q ^ 2 + B q ^ 2 = 1 := sin_sq_add_cos_sq _
theorem x_circle (q k : Momentum) : U q k ^ 2 + X q k ^ 2 = 1 := sin_sq_add_cos_sq _
theorem y_circle (q k : Momentum) : V q k ^ 2 + Y q k ^ 2 = 1 := sin_sq_add_cos_sq _

theorem A_le (q : Momentum) : A q ≤ 1 := cos_le_one _
theorem a_le (q : Momentum) : a q ≤ 1 := sin_le_one _
theorem B_le (q : Momentum) : B q ≤ 1 := cos_le_one _
theorem b_le (q : Momentum) : |b q| ≤ 1 := abs_sin_le_one _
theorem X_le (q k : Momentum) : |X q k| ≤ 1 := abs_cos_le_one _
theorem U_le (q k : Momentum) : |U q k| ≤ 1 := abs_sin_le_one _
theorem Y_le (q k : Momentum) : |Y q k| ≤ 1 := abs_cos_le_one _
theorem V_le (q k : Momentum) : |V q k| ≤ 1 := abs_sin_le_one _

theorem double_x (q : Momentum) : cos q.1 = 2 * a q * A q := by
  rw [a,A,←sin_two_mul,px,mul_div_cancel₀ _ two_ne_zero,sin_pi_div_two_sub]

theorem double_y (q : Momentum) : cos q.2 = 1-2*b q^2 := by
  rw [b,sin_sq_eq_half_sub,py,mul_div_cancel₀ _ two_ne_zero,cos_neg]
  ring

theorem product (hq : q ∈ curve) : a q * A q = b q ^ 2 := by
  linarith [(coords_of_point hq).2.2,double_x q,double_y q]

theorem B_ge (hq : q ∈ curve) : 1/2 ≤ B q := by
  obtain ⟨h,g⟩ := abs_le.mp (principal hq).2
  have hb : 0 ≤ B q := cos_nonneg_of_mem_Icc (by
    rw [Set.mem_Icc,py]
    constructor <;> linarith [pi_pos])
  nlinarith [b_circle q,double_y q,(coords_of_point hq).2.1]

theorem J_eq (hq : q ∈ curve) : J q = 2 * |b q| * B q := by
  have hh : 0 ≤ B q := by linarith [B_ge hq]
  have he : 2*b q*B q = -sin q.2 := by
    rw [b,B,←sin_two_mul,py,mul_div_cancel₀ _ two_ne_zero,sin_neg]
  simpa only [J,abs_mul,abs_neg,abs_of_nonneg hh,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    using (congrArg abs he).symm

theorem b_pos (hq : q ∈ curve) (hj : 0 < J q) : 0 < |b q| := by
  by_contra! hn
  have he := le_antisymm hn (abs_nonneg _)
  rw [J_eq hq,he] at hj
  simp at hj

theorem J_comp (hq : q ∈ curve) : |b q| ≤ J q ∧ J q ≤ 2*|b q| := by
  rw [J_eq hq]
  constructor <;> nlinarith [B_le q,B_ge hq,abs_nonneg (b q)]

theorem a_pos (hq : q ∈ curve) (hj : 0 < J q) : 0 < a q := by
  have h := b_pos hq hj
  have hh := pow_pos h 2
  rw [sq_abs,← product hq] at hh
  exact pos_of_mul_pos_left hh (A_nonneg hq)

theorem A_pos (hq : q ∈ curve) (hj : 0 < J q) : 0 < A q := by
  have h := b_pos hq hj
  have hh := pow_pos h 2
  rw [sq_abs,← product hq] at hh
  exact pos_of_mul_pos_right hh (a_nonneg hq)

def horizontal (q k : Momentum) := A q*X q k+B q*Y q k-1
def vertical (q k : Momentum) := a q*U q k+b q*V q k

theorem first_leg (q k : Momentum) : g k = horizontal q k - vertical q k := by
  have hh (s t : ℝ) : cos t = cos s*cos (t-s) - sin s*sin (t-s) := by
    rw [←cos_add,add_sub_cancel]
  unfold g horizontal vertical a A b B X Y U V
  rw [hh (px q) k.1,hh (py q) k.2]
  ring

theorem second_leg (q k : Momentum) : g (Q-q-k) = horizontal q k + vertical q k := by
  unfold g horizontal vertical a A b B X Y U V
  rw [show (Q-q-k).1 = px q - (k.1-px q) by simp [Q,px]; ring,
    show (Q-q-k).2 = py q - (k.2-py q) by simp [Q,py]; ring,
    cos_sub (px q) (k.1-px q),cos_sub (py q) (k.2-py q)]
  ring

theorem legs (h : radius q k ≤ s) : |horizontal q k| ≤ s ∧ |vertical q k| ≤ s := by
  obtain ⟨hu,hv⟩ := radius_legs q k
  rw [first_leg,abs_le] at hu
  rw [second_leg,abs_le] at hv
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end Mid
end LZ
end Moat
