module

public import Moat.BathTensor
public import Moat.BathCoherent

/-! # Recovering displaced moments from finite reservoir vectors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


variable (t : X → ℂ)

def factor := ∑' n : ℕ, weight t ^ n / (n.factorial : ℝ)

theorem factor_pos : 0 < factor t := by
  have := weight_nonneg t
  exact (summable_pow_div_factorial (weight t)).tsum_pos (fun _ => by positivity) 0 (by simp)

theorem pulse_limit : Tendsto (fun n => ‖pulse t n‖) atTop (𝓝 (√(factor t))) := by
  have h := (summable_pow_div_factorial (weight t)).hasSum.tendsto_sum_nat.sqrt
  simpa only [factor,←pulse_sq,sqrt_sq (norm_nonneg _)] using h

theorem sector_limit : Tendsto (fun n => ‖sector t n‖) atTop (𝓝 0) := by
  have h := (summable_pow_div_factorial (weight t)).tendsto_atTop_zero.sqrt
  simpa only [←sector_sq,sqrt_sq (norm_nonneg _),sqrt_zero] using h

def layers (n : ℕ) (a b c : Wave Y) :=
  tensor a (pulse t (n+2)) + tensor b (pulse t (n+1)) + tensor c (pulse t n)

omit [Fintype Y] in
theorem expand (n : ℕ) (a b c : Wave Y) :
    layers t n a b c - tensor (a+b+c) (pulse t n) =
      tensor (a+b) (sector t n) + tensor a (sector t (n+1)) := by
  rw [layers,pulse_succ t (n+1),pulse_succ t n]
  simp only [map_add,LinearMap.add_apply]
  abel

omit [Fintype Y] in
theorem layer_limit (a b c : Wave Y) :
    Tendsto (fun n => ‖layers t n a b c‖^2) atTop (𝓝 (‖a+b+c‖^2 * factor t)) := by
  have h₁ := (pulse_limit t).const_mul ‖a+b+c‖
  have h₂ := ((sector_limit t).const_mul ‖a+b‖).add
    (((sector_limit t).comp (tendsto_add_atTop_nat 1)).const_mul ‖a‖)
  simp only [Function.comp_def,mul_zero,add_zero] at h₂
  have hl := h₁.sub h₂
  have hu := h₁.add h₂
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have h : Tendsto (fun n => ‖layers t n a b c‖) atTop (𝓝 (‖a+b+c‖ * √(factor t))) := by
    have hh (n : ℕ) : |‖layers t n a b c‖-‖a+b+c‖*‖pulse t n‖| ≤
        ‖a+b‖*‖sector t n‖ + ‖a‖*‖sector t (n+1)‖ := by
      rw [←tensor_norm]
      refine (abs_norm_sub_norm_le ..).trans ?_
      rw [expand,←tensor_norm,←tensor_norm]
      exact norm_add_le ..
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun i => by linarith only [(abs_le.mp (hh i)).1])
      (fun i => by linarith only [(abs_le.mp (hh i)).2])
  simpa only [mul_pow,sq_sqrt (factor_pos t).le] using h.pow 2

end Bath
end Moat
