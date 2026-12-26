module

public import Moat.FourierCommutator

/-! # Phase volume at fixed total momentum bounds the commutator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


def profile (v : Site L → I → Ink L) (P : Site L) :=
  ∑ i, ‖fourier (fun x => v x i) P‖^2

def phaseVolume (p : J → Site L → ℝ) (g : J → I → Site L → ℝ) (P : Site L) :=
  ∑ l, ∑ q, p l (P-q) * ∑ i, g l i q ^ 2

theorem blend_sq (g : I → Site L → ℝ) (v : Site L → I → Ink L) (q P : Site L) :
    ‖fourier (blend g q v) P‖^2 ≤ (∑ i, g i q ^ 2) * profile v P := by
  have he : fourier (blend g q v) P = ∑ i, (g i q : ℂ) • fourier (fun x => v x i) P := by
    simp only [blend,fourier,smul_sum,smul_smul,mul_comm (conj (plane P _))]
    rw [sum_comm]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,profile]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i => |g i q|)
    (fun i => ‖fourier (fun x => v x i) P‖)

theorem profile_sum (v : Site L → I → Ink L) (hv : ∀ x, ∑ i, ‖v x i‖^2 ≤ 1) :
    ∑ P, profile v P ≤ volume L := by
  rw [show ∑ P, profile v P = ∑ x, ∑ i, ‖v x i‖^2 by
        unfold profile
        rw [sum_comm]
        simp_rw [parseval]
        rw [sum_comm]]
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,card_site,Nat.cast_pow,volume] using
    sum_le_sum (s:=univ) fun x _ => hv x

theorem across_total (f : J → Site L → Site L → ℝ) :
    ∑ l, ∑ k, ∑ q, f l k q = ∑ P, ∑ l, ∑ q, f l (P-q) q := by
  rw [sum_comm (s := univ) (t := univ) (f:=fun P l => ∑ q, f l (P-q) q)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun P q => f l (P-q) q)]
  refine sum_congr rfl fun q _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight q) _ _ fun k => ?_
  simp

theorem comm_budget {p : J → Site L → ℝ} {g : J → I → Site L → ℝ}
    {v : Site L → I → Ink L} {C : ℝ} (hp : ∀ l k, 0 ≤ p l k)
    (hv : ∀ x, ∑ i, ‖v x i‖^2 ≤ 1)
    (hc : 0 ≤ C) (h : ∀ P, phaseVolume p g P ≤ C) :
    ∑ l, commForm (packet (p l)) (frequencies (g l)) v ≤ 2*C := by
  have hV := volume_pos L
  simp_rw [comm_eval]
  rw [←mul_sum,across_total]
  refine le_trans (b := 2/volume L * (C * ∑ P, profile v P)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun P _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h P)
      (sum_nonneg fun _ _ => sq_nonneg _))
    rw [phaseVolume,sum_mul]
    refine sum_le_sum fun l _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun q _ => ?_
    rw [sub_add_cancel,mul_assoc]
    exact mul_le_mul_of_nonneg_left (blend_sq _ _ _ _) (hp _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (profile_sum v hv) hc) (by positivity : 0 ≤ 2/volume L)).trans_eq ?_
  field_simp

end Localized
end Moat
