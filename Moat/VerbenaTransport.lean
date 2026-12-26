module

public import Moat.VerbenaShift

/-! # Outer and inner displacement on a cubic kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.Skein (Ax strip cancel add_le zero_phase)

def boost (h : Skein.Index L) (j : Index L) :=
  phase h.1 j.2.1 * (phase h.2.1 j.2.2.1 * phase h.2.2 j.2.2.2)

theorem outer (d : ℝ) (h : Skein.Index L) (A : Symbol L I)
    (T : Input L I E) (j : Index L) :
    key (1/d) (boost h j) • field A T j =
      field A T j + field (delta d (0,h) A) T j := by
  rw [moved,field_sum]
  simp only [smul_sum,←sum_add_distrib,smul_smul,tone,zero_phase,one_mul,←add_smul]
  refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  congr 1
  unfold key boost
  ring

theorem inner (d : ℝ) (v : Site L × Site L) (A : Symbol L I)
    (T : Input L I E) (j : Index L) :
    field A (Skein.insert d v T) j =
      factor d v.1 (v.2-j.1) • field A T j +
      phase v.1 (v.2-j.1) • field (delta d (v.1,0,0,0) A) T j := by
  rw [moved,field_sum,field_sum]
  simp only [Skein.insert,smul_sum,←sum_add_distrib,smul_smul,tone,zero_phase,mul_one,←add_smul]
  refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  congr 1
  unfold factor key
  rw [show phase v.1 (v.2-u) =
    phase v.1 (v.2-j.1)*phase v.1 (j.1-u) by rw [←phase_add];congr 1;abel]
  ring

theorem outer_estimate (d : ℝ) (h : Skein.Index L) (A : Symbol L I)
    (T : Input L I E) (j : Index L) :
    ‖key (1/d) (boost h j)‖^2*‖field A T j‖^2 ≤
      2*‖field A T j‖^2 + 2*‖field (delta d (0,h) A) T j‖^2 := by
  rw [←mul_pow,←norm_smul,outer]
  exact add_le ..

theorem inner_estimate (hd : 0 < d) (v : Site L × Site L) (A : Symbol L I)
    (T : Input L I E) (j : Index L) :
    let U := Skein.strip d v T
    (‖factor d v.1 (v.2-j.1)‖^2)⁻¹*‖field A T j‖^2 ≤
      2*‖field A U j‖^2 + 2*‖field (delta d (v.1,0,0,0) A) U j‖^2 := by
  intro U
  have he := inner d v A U j
  rw [show Skein.insert d v U = T from cancel hd v T] at he
  have hh := add_le (factor d v.1 (v.2-j.1) • field A U j)
    (phase v.1 (v.2-j.1) • field (delta d (v.1,0,0,0) A) U j)
  rw [←he,norm_smul,norm_smul,mul_pow,phase_norm,one_mul] at hh
  have hf := factor_min hd v.1 (v.2-j.1)
  have hp := zero_lt_one.trans_le hf
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [hh,le_mul_of_one_le_left
    (sq_nonneg ‖field (delta d (v.1,0,0,0) A) U j‖) (one_le_pow₀ (n:=2) hf)]

end Verbena
end Moat
