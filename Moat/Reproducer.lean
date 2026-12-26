module

public import Moat.FilterForm
public import Moat.VectorShift

/-! # Positive reproducing weights for a family of shifted first legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


variable {Z Y : Finset (Site L)}

def pad (Z Y : Finset (Site L)) (l k : Site L) :=
  (∑ z ∈ Z, ∑ b ∈ Y, if l+z-b = k then (1:ℝ) else 0)/Z.card

def Buffer (Z Y : Finset (Site L)) :=
  0 < (Z.card:ℝ) ∧ (Y.card:ℝ) ≤ 4 * Z.card ∧ ∀ u ∈ Z, ∀ v ∈ Z, u+v ∈ Y

omit [NeZero L] in
theorem pad_nonneg (Z Y : Finset (Site L)) (l k : Site L) : 0 ≤ pad Z Y l k := by
  unfold pad
  positivity

omit [NeZero L] in
theorem Buffer.reproduce (h : Buffer Z Y) (l k : Site L) (he : mark Z l k ≠ 0) :
    1 ≤ pad Z Y l k := by
  have hl : l ∈ shiftSet Z k := by
    by_contra hn
    simp [mark,changeLeg,hn] at he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
  rw [pad,le_div_iff₀ h.1,one_mul]
  conv => lhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  refine le_trans ?_ (single_le_sum
    (f:=fun b => if k+u+z-b = k then (1:ℝ) else 0) (fun _ _ => by positivity) (h.2.2 u hu z hz))
  simp [show k+u+z-(u+z) = k by abel]

theorem Buffer.total (h : Buffer Z Y) (k : Site L) :
    ∑ l, pad Z Y l k = Y.card := by
  simp only [pad,←sum_div]
  rw [sum_comm]
  have he (z b : Site L) : ∑ l, (if l+z-b = k then (1:ℝ) else 0) = 1 := by
    simp [sub_eq_iff_eq_add,←eq_sub_iff_add_eq]
  simp_rw [show ∀ z, ∑ l, ∑ b ∈ Y, (if l+z-b = k then (1:ℝ) else 0) =
      ∑ b ∈ Y, ∑ l, (if l+z-b = k then (1:ℝ) else 0) from fun _ => sum_comm,he]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have hh := h.1
  field_simp

theorem pad_formula (Z Y : Finset (Site L)) (l x y : Site L) :
    packet (pad Z Y l) x y =
      (∑ z ∈ Z, ∑ b ∈ Y, outer (l+z-b) x y) / (Z.card : ℂ) := by
  simp only [packet,pad,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,div_mul_eq_mul_div,
    ←sum_div,sum_mul]
  rw [sum_comm]
  refine congrArg (· / (Z.card:ℂ)) (sum_congr rfl fun z _ => ?_)
  rw [sum_comm]
  simp [outer]

theorem diff_outer (l z b x y : Site L) :
    outer (l+z-b) x y = (volume L:ℂ)^2 * outer l x y * outer z x y * conj (outer b x y) := by
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [outer,plane,volume,Complex.ofReal_pow,Complex.ofReal_natCast,
    sub_eq_add_neg,phase_comm (l+z+-b),phase_add,phase_neg,phase_comm x l,phase_comm x z,
    phase_comm x b,phase_comm y l,phase_comm y z,phase_comm y b,map_div₀,map_natCast,
    map_mul,starRingEnd_self_apply]
  field_simp

theorem pad_kernel (Z Y : Finset (Site L)) (l x y : Site L) :
    packet (pad Z Y l) x y =
      ((volume L:ℂ)^2 * outer l x y * kernel Z x y * conj (kernel Y x y)) / Z.card := by
  rw [pad_formula]
  simp_rw [diff_outer]
  simp only [kernel,outer,map_sum,mul_sum,sum_mul]
  rw [sum_comm]

theorem pad_norm (Z Y : Finset (Site L)) (l x y : Site L) :
    ‖packet (pad Z Y l) x y‖ =
      volume L / Z.card * (‖kernel Z x y‖ * ‖kernel Y x y‖) := by
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [pad_kernel,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    outer,plane_norm,Complex.norm_conj,Complex.norm_natCast,volume]
  ring_nf
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
  field_simp

theorem kernel_swap (Z : Finset (Site L)) (x y : Site L) :
    ‖kernel Z x y‖ = ‖kernel Z y x‖ := by
  rw [←Complex.norm_conj (kernel Z y x)]
  simp [kernel,map_sum,mul_comm]

theorem Buffer.coupling (h : Buffer Z Y) (l : Site L) :
    Coupling (packet (pad Z Y l)) 2 := by
  refine ⟨fun x y => ?_,fun y => ?_⟩
  · rw [pad_norm,pad_norm,kernel_swap Z x y,kernel_swap Y x y]
  simp_rw [pad_norm,kernel_swap _ _ y]
  rw [←mul_sum]
  have hp := volume_pos L
  have hz := h.1
  refine (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity : 0 ≤ volume L/Z.card)).trans ?_
  change volume L/Z.card * (√(weight (kernel Z y)) * √(weight (kernel Y y))) ≤ 2
  rw [kernel_weight,kernel_weight]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  linarith only [h.2.1]

end Localized
end Moat
