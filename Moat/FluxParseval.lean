module

public import Moat.FluxSource

/-! # A weighted Parseval estimate at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

def entry (Q : J → H → Site L → ℝ) (T : Skein.Input L J E)
    (P v : Site L) (i : J × H) := (Q i.1 i.2 v:ℂ) • modes T (P+v) i.1

theorem expand (W : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ)
    (T : Skein.Input L J E) (P v : Site L) :
    source (collapse W Q) T P v = ∑ i, (W P i:ℂ) • entry Q T P v i := by
  simp only [source,collapse,entry,Fintype.sum_prod_type,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_smul,smul_smul]

theorem diagonal (W : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ)
    (T : Skein.Input L J E) (P v : Site L) :
    ‖source (collapse W Q) T P v‖^2 ≤
      (∑ i, W P i^2)*∑ i, ‖entry Q T P v i‖^2 := by
  rw [expand]
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    Skein.dot (fun i => (W P i:ℂ)) (entry Q T P v)

theorem translated (Q : J → H → Site L → ℝ) (T : Skein.Input L J E) (v : Site L) :
    (∑ P, ∑ i, ‖entry Q T P v i‖^2) =
      ∑ j, (∑ h, Q j h v ^ 2) * ∑ ζ, ‖modes T ζ j‖^2 := by
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun h _ => ?_
  simp only [entry,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum]
  exact congrArg (Q j h v ^ 2 * ·)
    (Equiv.sum_comp (Equiv.addRight v) (fun ζ => ‖modes T ζ j‖^2))

def tally (b : Site L → ℝ) (Q : J → H → Site L → ℝ) (j : J) :=
  ∑ v, b v * ∑ h, Q j h v ^ 2

theorem parseval (b : Site L → ℝ) (Q : J → H → Site L → ℝ) (T : Skein.Input L J E) :
    (∑ v, ∑ P, b v * ∑ i, ‖entry Q T P v i‖^2) =
      ∑ j, tally b Q j * ∑ ζ, ‖modes T ζ j‖^2 := by
  simp only [←mul_sum,translated]
  simp_rw [mul_sum (s:=univ (α:=J))]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [tally,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem weighted (Q : J → H → Site L → ℝ) (T : Skein.Input L J E)
    {b : Site L → ℝ} (hb : ∀ j, tally b Q j ≤ B) :
    (∑ v, ∑ P, b v * ∑ i, ‖entry Q T P v i‖^2) ≤ B*∑ y, ∑ j, ‖T y j‖^2 := by
  rw [parseval,←energy T,mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (sum_nonneg fun _ _ => sq_nonneg _)

end Flux
end Moat
