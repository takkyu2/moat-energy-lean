module

public import Moat.LimeLocal

/-! # Use two independent error parameters for compact approximation and exchange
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

variable {Ω : Site L → Prop} {g h m : Site L → Site L → ℝ}

def penalty (τ δ D G B X Y : ℝ) :=
  4*τ*G + (3+2/τ+4*τ)*B + δ*D*X + (3+1/δ+2/τ+4*τ)*D*Y

theorem transfer [InnerProductSpace ℂ E] (hσ : 0 < σ) (hw : 0 < w) (ha : 0 ≤ a)
    (ht : 0 < τ) (hd : 0 < δ) (hD : 0 ≤ D)
    (hf : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖)
    (hs : ∀ P v, V P v ≠ 0 → Ω v)
    (hu : ∀ P v, U P v ≠ 0 →
      left σ w P v ≤ g P v ∧ direct σ P v - m P v ≤ g P v ∧ (Ω v → g P v ≤ D))
    (hv : ∀ P v, V P v ≠ 0 →
      left σ w P v ≤ D ∧ |direct σ P v - m P v| ≤ D) :
    PairLog.weighted a σ F ≤ bill m U + contact (3*a) U +
      (bill (fun P v => direct σ P v-m P v) V + 2*exchange σ V V) +
      penalty τ δ D (bill g U) (bill (tail Ω g) U) (bill (mask Ω) V) (bill (mask Ω) (U-V)) := by
  have hl := volume_pos L
  have hh : ∀ P v : Site L, 0 ≤ left σ w P v := fun P v =>
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (tax_nonneg ..) (Track.weight_pos ..)) (prop_pos ..)) hl.le
  have h₁ := localize (U:=U) (V:=V) (g:=g) (h:=fun P v => direct σ P v-m P v) hD hd hs
    (fun P v hz => (hu P v hz).2) (fun P v hz => (hv P v hz).2)
  have h₂ := residual (U:=U) (V:=V) (g:=g) (h:=left σ w) hs
    (fun P v hz => ⟨(hu P v hz).1,(hu P v hz).2.2⟩) (fun P v hz => (hv P v hz).1)
  have h₃ := bill_le (U:=U) (g:=left σ w) (m:=g) fun P v hz => (hu P v hz).1
  have h₄ : diagonal σ U = bill m U + bill (fun P v => direct σ P v-m P v) U := by
    rw [diag,←bill_sum]; simp only [add_comm (m _ _),sub_add_cancel]
  have h₅ := stability hw ht σ U V
  have h₆ := weighted hσ ha hf
  rw [h₄] at h₆
  rw [row,row] at h₅
  have h₇ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2+2/τ+4*τ)
  have h₈ := mul_le_mul_of_nonneg_left (bill_sub hh U V) ht.le
  have h₉ := mul_le_mul_of_nonneg_left h₃ ht.le
  unfold penalty
  simp only [div_eq_mul_inv] at h₁ h₅ h₇ ⊢
  linarith only [h₁,h₅,h₆,h₇,h₈,h₉]

end Lime
end Moat
