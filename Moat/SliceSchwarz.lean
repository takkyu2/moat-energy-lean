module

public import Moat.FourLegResult

/-! # Schwarz estimates with a restricted inverse square sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem weighted {X : Type} [Fintype X] {s : Finset X} {f g : X → ℝ}
    (hs : ∀ i, f i ≠ 0 → i ∈ s ∧ g i ≠ 0) (hu : ∑ i ∈ s, 1/g i^2 ≤ C) :
    (∑ i, f i)^2 ≤ C * ∑ i, g i^2 * f i^2 := by
  have hh (i : X) (_ : i ∈ s) : (1/g i)*(g i*f i) = f i := by
    by_cases hz : f i = 0
    · simp [hz]
    rw [←mul_assoc,div_mul_cancel₀ _ (hs i hz).2,one_mul]
  have he := sum_mul_sq_le_sq_mul_sq s (fun i => 1/g i) (fun i => g i*f i)
  rw [sum_congr rfl hh] at he
  simp only [div_pow,one_pow,mul_pow] at he
  rw [←sum_subset (subset_univ s) (fun i _ h => not_ne_iff.mp fun hi => h (hs i hi).1)]
  refine he.trans (mul_le_mul hu (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => by positivity) (by positivity) ?_)
  exact le_trans (by positivity) hu

theorem area {X : Type} [Fintype X] {s : Finset X} {f : X → ℝ}
    (hs : ∀ i, f i ≠ 0 → i ∈ s) (hu : (s.card:ℝ) ≤ C) :
    (∑ i, f i)^2 ≤ C * ∑ i, f i^2 := by
  simpa only [one_pow,one_mul] using weighted (g:=fun _ => 1) (f:=f) (s:=s)
    (fun i hi => ⟨hs i hi,one_ne_zero⟩) (C:=C) (by simpa using hu)

end Slice
end Moat
