module

public import Moat.PoppyModel

/-! # Polarization and a quantitative Young bound for complex Hilbert space columns
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cotton
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k u v l q P : Site L}
    {r w a b c σ t τ e δ α B D C R M n : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W Z : Site L → Site L → E} {F G H I J : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝑲" => Site L
local notation "𝒑" => propagator σ k u v
local notation "𝒔" => sumSq k u v
set_option maxHeartbeats 800000

def change (g h : E) := ‖g‖^2 + 2*(⟪g,h⟫_ℂ).re

theorem add (g h : E) : ‖g+h‖^2 = ‖h‖^2+change g h := by
  rw [norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,change]; ring

theorem point (z : ℝ) (g h : E) : change ((z:ℂ) • g) ((z:ℂ) • h) = z^2*change g h := by
  simp only [change,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem young (ht : 0 < τ) (g h : E) :
    2*(⟪g,h⟫_ℂ).re ≤ τ*‖g‖^2+1/τ*‖h‖^2 := by
  refine le_trans ?_ (Mint.scalar ht ‖g‖ ‖h‖)
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm ..))
    zero_le_two

theorem move (ht : 0 < τ) (g h i j : E) :
    change g h ≤ change i j + (1+2/τ)*‖g-i‖^2 + 2*τ*‖i‖^2 +
      τ*‖h‖^2 + 1/τ*‖h-j‖^2 := by
  have ht' : 0 < 1/τ := by positivity
  have h₁ := young ht i (g-i)
  have h₂ := young ht' (g-i) h
  rw [one_div_one_div] at h₂
  have h₃ := young ht i (h-j)
  have h₄ := add i (g-i)
  rw [add_sub_cancel] at h₄
  simp only [inner_sub_left,inner_sub_right,Complex.sub_re] at h₂ h₃
  unfold change at h₄ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄]

end Cotton
end Moat
