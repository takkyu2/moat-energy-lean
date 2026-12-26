module

public import Moat.AsterMove

/-! # A uniform Fourier comparison for the created column
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem parse (U V : 𝑲 → 𝑲 → E) (Y : 𝑲 → 𝑲 → E) (a b : ℝ) (hb : b^2 ≤ 1) :
    (∑ k, ∑ m, ‖fourier (fun x => U x m) k - (b:ℂ) • Y k m‖^2) ≤
      2*((∑ x, ∑ m, ‖U x m - (b:ℂ) • (a:ℂ) • V x m‖^2) +
         (∑ k, ∑ m, ‖(a:ℂ) • fourier (fun x => V x m) k - Y k m‖^2)) := by
  have he :
      (∑ x, ∑ m, ‖U x m - (b:ℂ) • (a:ℂ) • V x m‖^2) =
      ∑ k, ∑ m, ‖fourier (fun x => U x m) k -
        (b:ℂ) • (a:ℂ) • fourier (fun x => V x m) k‖^2 := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [←parseval]
    refine sum_congr rfl fun k _ => ?_
    simp only [fourier,smul_sub,sum_sub_distrib,smul_sum,smul_comm (conj _)]
  rw [he,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hh (p q r : E) : ‖p-(b:ℂ) • r‖^2 ≤
      2*(‖p-(b:ℂ) • q‖^2 + ‖q-r‖^2) := by
    refine (Maple.split _ ((b:ℂ) • q) _).trans ?_
    rw [←smul_sub,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left (sq_nonneg _) hb)) (by norm_num)
  exact hh _ _ _

end Aster
end Moat
