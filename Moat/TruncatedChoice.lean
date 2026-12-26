module

public import Moat.Truncated

/-! # One canonical hard state controlling both the energy and lost particles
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

theorem normalize (hp : 0 < ‖ψ‖) (a : ℝ) : ‖ψ‖^2 * cost a (unitVec ψ) = cost a ψ := by
  simp only [unitVec,cost,mul_sum,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,mul_pow,inv_pow]
  exact sum_congr rfl fun _ _ => by field_simp

theorem choose (h : State u N ψ) (ha : 0 < a) (hμ : 0 ≤ μ) (hs : a⁻¹+μ ≤ u.strength/2) :
    ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧
      cost a φ + μ*((N:ℝ)-M) ≤ form u ψ := by
  have he : ∑ j ∈ tags ψ, ‖part j ψ‖^2 = 1 := by rw [split_norm,h.unit,one_pow]
  have ht : (tags ψ).Nonempty := by
    by_contra! hn
    simp [hn] at he
  obtain ⟨j,hj,hc⟩ := exists_le_of_sum_le ht
    ((combined ha hμ hs ψ).trans_eq (show form u ψ =
      ∑ j ∈ tags ψ, ‖part j ψ‖^2 * form u ψ by rw [←sum_mul,he,one_mul]))
  have hp := part_pos hj
  have hf := count h.fixed hj
  refine ⟨N-number j,Nat.sub_le _ _,unitVec (part j ψ),
    ⟨fun m hm => part_fixed j h.fixed m (Finsupp.support_smul hm),
      (part_hard _ _).smul _,unitVec_norm hp⟩,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖part j ψ‖^2)
  rw [mul_add,normalize hp,Nat.cast_sub hf]
  linarith only [hc]

def parameter (u : Repulsion) : ℝ := 4*u.inverse

def lossPrice : Repulsion → ℝ
  | .hard => 1
  | .finite u _ => u/4

theorem parameter_nonneg (u : Repulsion) : 0 ≤ parameter u :=
  mul_nonneg (by norm_num) (inv_nonneg.mpr u.strength_nonneg)

theorem lossPrice_pos (u : Repulsion) : 0 < lossPrice u := by
  cases u with
  | hard => exact one_pos
  | finite u hu => exact div_pos hu (by norm_num)

theorem hard_witness (h : State u N ψ) :
    ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧
      cost (parameter u) φ + lossPrice u*((N:ℝ)-M) ≤ form u ψ := by
  cases u with
  | hard =>
    refine ⟨N,le_rfl,ψ,h,?_⟩
    simp [parameter,Repulsion.inverse,Repulsion.strength,at_zero,h.fits.form]
  | finite u hu =>
    apply choose h _ (lossPrice_pos _).le
    · simp only [parameter,Repulsion.inverse,Repulsion.strength,lossPrice]
      field_simp
      norm_num
    · simp only [parameter,Repulsion.inverse,Repulsion.strength]
      positivity

end Truncated
end Moat
