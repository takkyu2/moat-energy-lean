module

public import Moat.ValveLocal
public import Moat.CloudSquare

/-! # The mesh estimate on momentum windows in the actual periodic box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

open Moat.Cloud
variable {L : ℕ} [NeZero L] {Z : Finset (Site L)} {r : ℝ}

theorem brick_self {Z : Finset (Site L)} (hz : 0 < (Z.card:ℝ)) (x : Site L) :
    brick Z x x = 1 := by
  have he : kernel Z x x = (frac Z:ℂ) := by
    simp only [kernel,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      plane_norm,sum_const,nsmul_eq_mul]
    unfold frac volume
    push_cast
    ring
  rw [brick_eq,he,inv_mul_cancel₀ (by exact_mod_cast (frac_pos hz).ne')]

theorem square_eq (Z : Finset (Site L)) : square (A Z) = M Z := by
  funext i j
  exact sum_congr rfl fun k _ => by rw [A_swap Z i k]

theorem concrete (hz : Admissible r Z) (hr : 0 < r) :
    Mesh (A Z) (frac Z) 4000000 := by
  have hh := hz.2.1
  have hp := frac_pos hh
  refine ⟨⟨A_nonneg Z,A_sum hh,A_swap Z⟩,hp,by norm_num,?_,?_,?_⟩
  · intro i
    simp [A,brick_self hh]
  · intro i j
    exact mul_le_of_le_one_right hp.le
      (pow_le_one₀ (norm_nonneg _) (brick_le hh i j))
  · intro i j k
    rw [square_eq]
    exact (local_product (covers hr hz.2.2.1) i j k).trans
      (mul_le_mul_of_nonneg_right hz.2.2.2 (M_nonneg ..))

end Valve
end Moat
