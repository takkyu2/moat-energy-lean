module

public import Moat.CottonResult

/-! # Linearity and decomposition for the truncated trimer norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aloe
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


open Moat.Cotton
variable {g : Site L → Site L → ℝ}
local notation "𝕆" => Flux.outgoing m
local notation "𝑩" => localBill σ (R*w)
local notation "𝑳" => (𝑉^2/2)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝑴" => (PairLog.contact 1)
local notation "𝖋" => (𝖓 • triple (𝕆 (U+W)))
local notation "𝖌" => (𝖓 • triple (𝕆 (V+Z)))

omit [NeZero L] in
theorem sub (n : ℝ) (m : 𝑲 → 𝑲 → ℝ) (U W V Z : 𝑲 → 𝑲 → E) :
    ((4*n:ℝ):ℂ) • triple (Flux.outgoing m (U+W)) -
      ((4*n:ℝ):ℂ) • triple (Flux.outgoing m (V+Z)) =
    ((4*n:ℝ):ℂ) • triple (Flux.outgoing m ((U-V)+(W-Z))) := by
  funext k u v
  simp only [Pi.smul_apply,triple,Flux.outgoing,Pi.add_apply,Pi.sub_apply,smul_add,smul_sub]
  abel

theorem split (U W : 𝑲 → 𝑲 → E) :
    localBill σ t ((𝖓) • triple (𝕆 (U+W))) ≤
      (4*n)^2*(2*localBill σ t (triple (𝕆 U)) + 2*localBill σ t (triple (𝕆 W))) := by
  simp only [localBill,total,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have he : triple (𝕆 (U+W)) k u v = triple (𝕆 U) k u v + triple (𝕆 W) k u v := by
    simp only [triple,Flux.outgoing,Pi.add_apply,smul_add]
    abel
  split
  · rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,he,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Skein.add_le ..) (Lime.prop_pos _ _ _ _)).trans_eq
      (by ring)
  simp

end Aloe
end Moat
