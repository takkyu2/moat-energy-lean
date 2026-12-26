module

public import Moat.YarrowPull
public import Moat.YarrowWeight
public import Moat.SkeinTransport

/-! # The two traces of the tensor at the observed site
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yarrow
open Moat.LocalTest Moat.Guard Moat.Cradle Moat.Myrtle
variable {X I : Type} [Fintype X] [Fintype I] {t r : ℝ}
    {H G : I → X → ℂ} {f : X → ℂ} {w : I → ℝ}
    {V : I → I → Wave X}
local notation "𝑿" => Wave X
local notation "𝑽" => I → I → 𝑿
set_option maxHeartbeats 900000

def traceAt (V : 𝑽) (x j : I) := V x j+V j x

omit [Fintype X] in
theorem slice (hw : ∀ i, 1 ≤ w i) (V : 𝑽) (x : I) :
    ∑ j, w j*‖V x j‖^2 ≤ front w V := by
  have hp i := zero_le_one.trans (hw i)
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, w i*w j*‖V i j‖^2)
    (fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg _)) (mem_univ x))
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (hp _) (hw _)) (sq_nonneg _)

theorem traces (hw : ∀ i, 1 ≤ w i) (V : 𝑽) (x : I) :
    ∑ j, w j*‖traceAt V x j‖^2 ≤ 4*front w V := by
  have he := slice hw (Cradle.flip V) x
  rw [flip_front] at he
  unfold Cradle.flip at he
  have h : (∑ j, w j*‖traceAt V x j‖^2) ≤
      ∑ j, w j*(2*‖V x j‖^2+2*‖V j x‖^2) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Skein.add_le ..) (zero_le_one.trans (hw j))
  simp only [mul_add,mul_left_comm (w _) (2:ℝ),sum_add_distrib,←mul_sum] at h
  linarith only [h,he,slice hw V x]

theorem center (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    {x : I} (hc : ∀ j, contract H f V j = (r:ℂ) • traceAt V x j) :
    ∑ j, w j*‖contract H f V j‖^2 ≤ 16*front w V := by
  have hm := mul_le_mul_of_nonneg_left (traces hw V x) (sq_nonneg r)
  have hp := (sum_nonneg (s:=univ) fun j _ => mul_nonneg (zero_le_one.trans (hw j))
    (sq_nonneg ‖traceAt V x j‖)).trans (traces hw V x)
  simp only [hc,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_left_comm (w _) (r^2),←mul_sum]
  linarith only [hm,mul_le_mul_of_nonneg_right (show r^2 ≤ 4 by nlinarith only [hr,hr']) hp]

end Yarrow
end Moat
