module

public import Moat.ChiveMatrix

/-! # Pay for the number of active cells in a row, uniformly in the total number of cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chive
variable {X Y I J E : Type} [Fintype Y] [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B D d : ℝ} {n : ℕ} {A C : Y → I → ℂ}
set_option maxHeartbeats 750000

theorem sparse (S : Finset I) (v : I → E) (h : ∀ i, i ∉ S → v i = 0) :
    ‖∑ i, v i‖^2 ≤ (S.card:ℝ)*∑ i, ‖v i‖^2 := by
  let f := fun i => if i ∈ S then (1:ℂ) else 0
  have he (i : I) : f i • v i = v i := by
    by_cases hh : i ∈ S
    · simp [f,hh]
    simp [h i hh]
  have hf : (∑ i, ‖f i‖^2) = (S.card:ℝ) := by
    rw [←sum_subset (subset_univ S) (fun i _ hi => by simp [f,hi])]
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => by simp [f,hi])]
    simp
  simpa only [he,hf] using Skein.dot f v

theorem blocks {U : Y → I × J → ℂ} (S : Y → Finset I)
    (h : ∀ y i j, U y (i,j) ≠ 0 → i ∈ S y)
    (hc : ∀ y, ((S y).card:ℝ) ≤ B)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hh : ∀ i, (∑ y, ∑ j, ‖U y (i,j)‖^2) ≤ D) :
    Bound U (B*D) := by
  refine ⟨mul_nonneg hB hD,?_⟩
  intro E _ _ v
  simp only [Fintype.sum_prod_type]
  let V := fun y i => ∑ j, U y (i,j) • v (i,j)
  have ht (y : Y) (i : I) (hi : i ∉ S y) : V y i = 0 := by
    exact sum_eq_zero fun j _ => by
      have hz : U y (i,j) = 0 := Classical.byContradiction fun he => hi (h y i j he)
      rw [hz,zero_smul]
  rw [mul_assoc]
  refine le_trans (sum_le_sum fun y _ => (sparse (S y) (V y) (ht y)).trans
    (mul_le_mul_of_nonneg_right (hc y) (sum_nonneg fun _ _ => sq_nonneg _))) ?_
  rw [←mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (trace (A:=fun y j => U y (i,j)) (hh i)).2 E (fun j => v (i,j))

end Chive
end Moat
