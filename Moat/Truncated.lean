module

public import Moat.PressureCost

/-! # A hard compression that leaves the low-momentum cost unchanged to leading order
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Truncated
open Crush
variable {L N M : ℕ} [NeZero L] {ψ : Wave (Site L)} {u : Repulsion}
    {a b t x y d n μ : ℝ}

/-- The lower comparison dispersion. -/
def symbol (a x : ℝ) : ℝ := x^2/(1+a*x^2)

def cost (a : ℝ) (ψ : Wave (Site L)) :=
  ∑ k, symbol a (g (momentum k))*‖mode k ψ‖^2

theorem symbol_pos (ha : 0 ≤ a) (x : ℝ) : 0 ≤ symbol a x := by unfold symbol; positivity

theorem positive (ha : 0 ≤ a) (ψ : Wave (Site L)) : 0 ≤ cost a ψ :=
  sum_nonneg fun _ _ => mul_nonneg (symbol_pos ha _) (sq_nonneg _)

theorem at_zero (ψ : Wave (Site L)) : cost 0 ψ = kinetic ψ := by
  simp [kinetic_eq,cost,symbol]

theorem below (ha : 0 ≤ a) (ψ : Wave (Site L)) : cost a ψ ≤ kinetic ψ := by
  rw [kinetic_eq]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))))
    (sq_nonneg _)

theorem controls (ha : 0 ≤ a) (h : x^2 ≤ b) : x^2 ≤ (1+a*b)*symbol a x := by
  rw [symbol,mul_div_assoc',le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) (sq_nonneg x)]

theorem above (ha : 0 ≤ a) (ψ : Wave (Site L)) : kinetic ψ ≤ (1+9*a)*cost a ψ := by
  rw [kinetic_eq,cost,mul_sum,mul_comm 9]
  exact sum_le_sum fun k _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (controls ha (g_sq_le_nine _)) (sq_nonneg _)

theorem window (ha : 0 ≤ a) (ψ : Wave (Site L)) (S : Finset (Site L))
    (hs : ∀ k ∈ S, g (momentum k)^2 ≤ b) (hb : 0 ≤ b) :
    ∑ k ∈ S, g (momentum k)^2 * ‖mode k ψ‖^2 ≤ (1+a*b)*cost a ψ := by
  rw [cost,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun k _ _ => mul_nonneg (by positivity) (mul_nonneg (symbol_pos ha _) (sq_nonneg _))))
  exact sum_le_sum fun k hk => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (controls ha (hs k hk)) (sq_nonneg _)

theorem scalar (ha : 0 < a) (x : ℝ) {E : Type} [NormedAddCommGroup E] (v w : E) :
    symbol a x * ‖v-w‖^2 ≤ x^2*‖v‖^2 + a⁻¹ * ‖w‖^2 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2)
    (symbol_pos ha.le _)).trans ?_
  rw [symbol]
  field_simp
  linarith only [sq_nonneg (a*x^2*‖v‖-‖w‖)]

theorem modes (ψ : Wave (Site L)) (k : Site L) :
    ∑ j ∈ tags ψ, ‖mode k (part j ψ)‖^2 ≤ ‖mode k ψ - fourier (bad ψ) k‖^2 := by
  have he (j : Occ (Site L)) :
      mode k (part j ψ) = part j (mode k ψ - fourier (bad ψ) k) := by
    simp only [mode_apply,fourier,part_erase,bad,occupied_apply,HC.erase_apply,
      map_sum,map_smul,smul_sub,sum_sub_distrib,sub_sub_cancel]
  simp_rw [he]
  exact split_le _ _

theorem erase_cost (ha : 0 < a) (ψ : Wave (Site L)) :
    (∑ j ∈ tags ψ, cost a (part j ψ)) ≤ kinetic ψ + a⁻¹*pairs ψ := by
  unfold cost
  rw [sum_comm]
  simp_rw [← mul_sum]
  have he (k : Site L) :=
    (mul_le_mul_of_nonneg_left (modes ψ k) (symbol_pos ha.le (g (momentum k)))).trans
      (scalar ha _ _ _)
  refine (sum_le_sum (s:=univ) fun k _ => he k).trans ?_
  rw [sum_add_distrib,← kinetic_eq,← mul_sum,parseval]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_le ψ) (by positivity))

theorem combined (ha : 0 < a) (hμ : 0 ≤ μ) (hs : a⁻¹+μ ≤ u.strength/2)
    (ψ : Wave (Site L)) :
    ∑ j ∈ tags ψ, (cost a (part j ψ) + μ * ((number j : ℝ)*‖part j ψ‖^2)) ≤ form u ψ := by
  rw [sum_add_distrib,← mul_sum,form]
  have hl := mul_le_mul_of_nonneg_left (lost ψ) hμ
  linarith only [erase_cost ha ψ,hl,mul_le_mul_of_nonneg_right hs (pairs_nonneg ψ)]

end Truncated
end Moat
