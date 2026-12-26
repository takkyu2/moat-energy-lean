module

public import Moat.LimeRows

/-! # Stability of the signed remainder after removing the principal logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Shear
variable {o : Bool} {J g h m : Site L → Site L → ℝ}

omit [NeZero L] in
theorem delta (ht : 0 < τ) (x y : E) :
    |‖x‖^2-‖y‖^2| ≤ τ*‖y‖^2+(1+1/τ)*‖x-y‖^2 := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖x‖+‖y‖ by positivity)]
  have hh : ‖x‖+‖y‖ ≤ 2*‖y‖+‖x-y‖ := by linarith only [norm_sub_norm_le x y]
  refine (mul_le_mul hh (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add τ,←mul_assoc τ (1+1/τ),mul_add τ 1,mul_one_div_cancel ht.ne']
  linarith only [sq_nonneg (τ*‖y‖-‖x-y‖)]

omit [NeZero L] in
theorem signed (ht : 0 < τ) (x y : E)
    (hhi : x ≠ 0 → 0 ≤ B ∧ a ≤ B) (hlo : y ≠ 0 → |a| ≤ B) :
    a*‖x‖^2 ≤ a*‖y‖^2+τ*(B*‖y‖^2)+(1+1/τ)*(B*‖x-y‖^2) := by
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · simp [hx]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero,zero_add]
    obtain ⟨hb,ha⟩ := hhi hx
    exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (by rw [le_add_iff_nonneg_right];positivity))
  have hb := (abs_nonneg _).trans (hlo hy)
  have hh := le_abs_self (a*(‖x‖^2-‖y‖^2))
  rw [abs_mul] at hh
  linarith only [hh.trans (mul_le_mul (hlo hy) (delta ht x y) (abs_nonneg _) hb)]

theorem compare (ht : 0 < τ)
    (hhi : ∀ P v, U P v ≠ 0 → 0 ≤ g P v ∧ h P v ≤ g P v)
    (hlo : ∀ P v, V P v ≠ 0 → |h P v| ≤ g P v) :
    bill h U ≤ bill h V+τ*bill g V+(1+1/τ)*bill g (U-V) := by
  have hv := volume_pos L
  rw [bill,bill,bill,bill,mul_left_comm τ,mul_left_comm (1+1/τ),←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun v _ => sum_le_sum fun P _ =>
    signed ht _ _ (hhi P v) (hlo P v)

theorem result [InnerProductSpace ℂ E] (hσ : 0 < σ) (hw : 0 < w) (ha : 0 ≤ a)
    (ht : 0 < τ) (hf : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖)
    (hhi : ∀ P v, U P v ≠ 0 →
      left σ w P v ≤ g P v ∧ direct σ P v - m P v ≤ g P v)
    (hlo : ∀ P v, V P v ≠ 0 →
      left σ w P v ≤ g P v ∧ |direct σ P v - m P v| ≤ g P v) :
    PairLog.weighted a σ F ≤ bill m U + contact (3*a) U +
      (bill (fun P v => direct σ P v-m P v) V + 2*exchange σ V V) +
      3*τ*bill g V + (3+3/τ)*bill g (U-V) := by
  have hv := volume_pos L
  have hh : ∀ P v : Site L, 0 ≤ left σ w P v := fun P v =>
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (tax_nonneg ..) (Track.weight_pos ..)) (prop_pos ..)) hv.le
  have h₁ := Lime.compare (U:=U) (V:=V) (g:=g) (h:=fun P v => direct σ P v-m P v) ht
    (fun P v hz => ⟨(hh P v).trans (hhi P v hz).1,(hhi P v hz).2⟩)
    (fun P v hz => (hlo P v hz).2)
  have h₂ : levy σ w V ≤ bill g V := by
    rw [row]; exact bill_le fun P v hz => (hlo P v hz).1
  have h₃ : levy σ w (U-V) ≤ bill g (U-V) := by
    rw [row]
    refine bill_le fun P v hz => ?_
    by_cases he : U P v = 0
    · exact (hlo P v fun hn => hz (by simp [he,hn])).1
    exact (hhi P v he).1
  have h₄ : diagonal σ U = bill m U + bill (fun P v => direct σ P v-m P v) U := by
    rw [diag,←bill_sum]; simp only [add_comm (m _ _),sub_add_cancel]
  have h₅ := stability hw ht σ U V
  have h₆ := weighted hσ ha hf
  rw [h₄] at h₆
  have h₇ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2+2/τ)
  simp only [div_eq_mul_inv] at h₁ h₅ h₇ ⊢
  linarith only [h₁,h₅,h₆,mul_le_mul_of_nonneg_left h₂ ht.le,h₇]

end Lime
end Moat
