module

public import Moat.VerbenaKinetic
public import Moat.MyrtleInput

/-! # A positive Gram term in the third factorial moment
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aspen
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Verbena Moat.Myrtle
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {G : I → X → ℂ} {B : J → X → ℂ} {L : ℕ} [NeZero L] {a b d : ℝ}
set_option maxHeartbeats 700000


def mix (G : I → X → ℂ) (v : I → Wave X) (i : I) :=
  ∑ j, overlap (G i) (G j) • v j

theorem cross (G : I → X → ℂ) (v : I → Wave X) :
    0 ≤ ∑ i, (⟪occ G (v i),mix G v i⟫_ℂ).re := by
  have h := sum_nonneg (s:=univ) fun k _ =>
    gram_positive G (fun i => lower (G k) (v i))
  simp only [mix,occ_left]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,Complex.re_sum]
  rw [sum_comm]
  exact h

theorem cubic (G : I → X → ℂ) (φ : Wave X) :
    thrice G φ ≤ localMass G (occ G φ) := by
  let v (i : I) := lower (G i) φ
  have he : localMass G (occ G φ) =
      (∑ i, ‖occ G (v i)‖^2) + 2*(∑ i, (⟪occ G (v i),mix G v i⟫_ℂ).re) +
      (∑ i, ‖mix G v i‖^2) := by
    simp only [localMass,lower_occ,norm_add_sq (𝕜:=ℂ),sum_add_distrib,←mul_sum]
    rfl
  rw [he]
  exact (sum_le_sum (s:=univ) fun i _ => pairs_le G (v i)).trans
    ((le_add_of_nonneg_right (mul_nonneg zero_le_two (cross G v))).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)))

theorem included (h : Included B G) (φ : Wave X) : thrice B φ ≤ thrice G φ := by
  refine (sum_le_sum (s:=univ) fun i _ => h.twice_le (lower (B i) φ)).trans ?_
  unfold thrice twice
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (le_trans (h (lower (G k) (lower (G j) φ))) ?_)
  · exact le_of_eq (sum_congr rfl fun i _ => by
      rw [lower_comm (G j) (B i),lower_comm (G k) (B i)])
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [lower_comm (G i) (G k),lower_comm (G i) (G j)])

end Aspen
end Moat
