module

public import Moat.CactusTrace
public import Moat.Counting

/-! # Thin shell gain on the exchanged legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cactus
open Moat.Chords Moat.Skein
variable {L : ℕ} [NeZero L] {E X : Type} [NormedAddCommGroup E]
    {x k p q P v : Site L} {r s t σ ε a B : ℝ}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 750000

theorem thin {U : 𝑲 → 𝑲 → E} (hs : 0 < s) (hL : 1 ≤ s*L)
    (h : ∀ P k, U P k ≠ 0 → height k ≤ s) (P v : 𝑲) :
    (∑ k, ‖U (P-k+v) k‖)^2 ≤ 8*s*𝑽 * ∑ k, ‖U (P-k+v) k‖^2 := by
  have hv := volume_pos L
  have he : (∑ k, ‖U (P-k+v) k‖) = ∑ k ∈ shell L s, ‖U (P-k+v) k‖ := by
    symm
    exact sum_subset (subset_univ _) fun k _ hk => norm_eq_zero.mpr (by_contra fun hn =>
      hk (mem_shell.mpr (h _ _ hn)))
  rw [he]
  have hc := sum_mul_sq_le_sq_mul_sq (shell L s) (fun _ => (1:ℝ)) (fun k => ‖U (P-k+v) k‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul (shell_card hs.le hL)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    (by positivity) (by positivity))

theorem translate (U : 𝑲 → 𝑲 → E) :
    ∑ v, ∑ P, ∑ k, ‖U (P-k+v) k‖^2 = 𝑽 * ∑ k, ∑ P, ‖U P k‖^2 := by
  have hh (v : 𝑲) : (∑ P, ∑ k, ‖U (P-k+v) k‖^2) = ∑ k, ∑ P, ‖U P k‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => Equiv.sum_comp
      ((Equiv.subRight k).trans (Equiv.addRight v)) (fun P => ‖U P k‖^2)
  simp only [hh,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,volume]

end Cactus
end Moat
