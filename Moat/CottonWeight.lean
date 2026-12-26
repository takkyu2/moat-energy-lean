module

public import Moat.PoppyModel

/-! # Exact cyclic weight for the kinetic difference of two trimer tests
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

def leg (a : ℝ) (k : 𝑲) := (1+a*height k^2)*height k^2

def quart (k u v : 𝑲) := height k^4+height u^4+height v^4

def extra (σ : ℝ) (k u v : 𝑲) := quart k u v*propagator σ k u v^2

def charge (a σ : ℝ) (k u v : 𝑲) :=
  (leg a k+leg a u+leg a v)*propagator σ k u v^2

omit [NeZero L] in
theorem rotate (a σ : ℝ) (k u v : 𝑲) : charge a σ u v k = charge a σ k u v := by
  rw [charge,charge,prop_rotate σ k u v]
  ring

omit [NeZero L] in
theorem decompose (ha : σ^2 ≤ 𝒔) (a : ℝ) :
    charge a σ k u v = 𝒑 + a*extra σ k u v := by
  have h : 𝒔 * 𝒑^2 = 𝒑 := by
    rw [physical ha,sq,←mul_assoc,mul_comm 𝒔]
    by_cases he : 𝒔 = 0
    · simp [he]
    rw [inv_mul_cancel₀ he,one_mul]
  rw [←h]
  unfold charge extra leg
  unfold sumSq quart
  ring

omit [NeZero L] in
theorem bounded (hσ : 0 < σ) (k u v : 𝑲) :
    0 ≤ extra σ k u v ∧ extra σ k u v ≤ 1 := by
  have ht := inverse_cap hσ k u v
  have hh : quart k u v ≤ sumSq k u v ^ 2 := by
    unfold quart sumSq
    linarith only [mul_nonneg (sq_nonneg (height k)) (sq_nonneg (height u)),
      mul_nonneg (sq_nonneg (height k)) (sq_nonneg (height v)),
      mul_nonneg (sq_nonneg (height u)) (sq_nonneg (height v))]
  refine ⟨by unfold extra quart;positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (by
    rw [←mul_pow];exact pow_le_one₀ ht.1 ht.2)

theorem price (a σ : ℝ) (F : 𝑲 → 𝑲 → 𝑲 → E) :
    𝑉^2/2*PairLog.weighted a σ F =
    total (fun k u v => leg a k * (propagator σ k u v^2 * ‖triple F k u v‖^2)) := by
  have hv := volume_pos L
  rw [PairLog.weighted,←mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [total,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [coefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,leg,height,sq_abs]
  field_simp

end Cotton
end Moat
