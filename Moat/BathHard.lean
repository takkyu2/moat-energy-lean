module

public import Moat.BathInequality

/-! # Precise hard-core cost before lifting to auxiliary modes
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


open Crush

theorem part_total (χ : Wave X) (r : Occ X) :
    mass (part r χ) + number r*‖part r χ‖^2 =
      ∑ m ∈ χ.support with high m = r, (number m:ℝ)*‖χ m‖^2 := by
  rw [mass,total_number,norm_ket_sq,mul_sum,←sum_add_distrib]
  refine sum_bij (fun m _ => m+r) (fun m hm => mem_filter.mpr ((part_mem _ _ _).mp hm))
    (fun _ _ _ _ he => add_right_cancel he) ?_ ?_
  · intro m hm
    have hh := mem_filter.mp hm
    exact ⟨m-r,(part_mem _ _ _).mpr (by rw [subtract hh.2];exact hh),subtract hh.2⟩
  · intro m hm
    rw [part_apply,ite_eq_left ((part_mem _ _ _).mp hm).2,number_add,Nat.cast_add,add_mul]

omit [Fintype X] in
theorem high_tag (χ : Wave X) {m : Occ X} (hm : m ∈ χ.support) : high m ∈ tags χ :=
  mem_image_of_mem high hm

theorem total_split (χ : Wave X) :
    (∑ r ∈ tags χ, mass (part r χ)) +
      (∑ r ∈ tags χ, (number r:ℝ)*‖part r χ‖^2) = mass χ := by
  rw [←sum_add_distrib,mass,total_number]
  simp_rw [part_total]
  exact sum_fiberwise_of_maps_to (fun _ hm => high_tag χ hm) _

theorem force_curvature (ψ : Wave (Site L)) :
    force ψ ≤ curvature ann ψ := by
  unfold force curvature
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (HC.keep_norm _ _) _

theorem hard_estimate (h : Supports .hard L n μ) {t : ℝ} (ht : 0 < t) :
    Estimate L (offset .hard L n μ) μ (9+t+μ) (1/t) := by
  intro ψ
  have hp := sum_le_sum (s:=tags ψ) fun r _ => h.2 (part r ψ) (part_hard _ _)
  simp only [sum_add_distrib,←sum_div,←mul_sum,split_norm,fun r => (part_hard r ψ).form .hard] at hp
  have hl : ∑ r ∈ tags ψ, mass (part r ψ) ≤ mass ψ :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)) (total_split ψ).le
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 100)) (Nat.cast_nonneg (α:=ℝ) L)
  have h₂ := mul_le_mul_of_nonneg_left (lost ψ) h.1
  have h₃ := congrArg (fun c => μ*c) (total_split ψ)
  have h₄ := div_le_div_of_nonneg_right (force_curvature ψ) ht.le
  simp only [div_eq_mul_inv] at hp h₁ h₄ ⊢
  have hc := clean_le ψ ht
  simp only [div_eq_mul_inv] at hc
  linarith only [h₁,h₂,h₃,h₄,hp,hc,split_kinetic ψ]

end Bath
end Moat
