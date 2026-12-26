module

public import Moat.TrayMatrix
public import Moat.Aperture

/-! # Uniform one-leg resolvent and its radial tail on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L


def radial (σ : ℝ) (k : Site L) := (max (σ^2) (height k^2))⁻¹

omit [NeZero L] in
theorem radial_pos (hσ : 0 < σ) (k : Site L) : 0 < radial σ k := by
  unfold radial
  exact inv_pos.mpr ((sq_pos_of_pos hσ).trans_le (le_max_left _ _))

omit [NeZero L] in
theorem radial_le (hσ : 0 < σ) (k : Site L) : radial σ k ≤ (σ^2)⁻¹ :=
  inv_anti₀ (sq_pos_of_pos hσ) (le_max_left _ _)

theorem increment (hσ : 0 < σ) (k : Site L) :
    radial σ k ≤ radial (2*σ) k + if k ∈ shell L (2*σ) then (σ^2)⁻¹ else 0 := by
  split
  · exact (radial_le hσ k).trans (le_add_of_nonneg_left (radial_pos (by positivity) k).le)
  next hn =>
    have hh : 2*σ ≤ height k := le_of_not_ge (fun h => hn (mem_shell.mpr h))
    rw [add_zero,radial,radial,max_eq_right (pow_le_pow_left₀ hσ.le
      (show σ ≤ height k by linarith only [hσ,hh]) _),
      max_eq_right (pow_le_pow_left₀ (by positivity) hh _)]

theorem total (hσ : 0 < σ) (hl : 1 ≤ σ*L) :
    ∑ k : Site L, radial σ k ≤ 32*𝑽/σ := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/σ) (by norm_num : (1:ℝ) < 2)
  induction m generalizing σ with
  | zero =>
    rw [pow_zero,div_lt_iff₀ hσ,one_mul] at hm
    refine (sum_le_sum fun k _ => radial_le hσ k).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,show (Fintype.card (Site L):ℝ) = 𝑽 by
      simp [volume,sq]]
    have hv := volume_pos L
    field_simp
    linarith only [hm]
  | succ m ih =>
    have h₂ : 0 < 2*σ := by positivity
    have h₁ : 1 ≤ (2*σ)*L := by linarith only [hl]
    have hh := ih h₂ h₁ (by
      rw [pow_succ,div_lt_iff₀ hσ] at hm
      rw [div_lt_iff₀ h₂]
      linarith only [hm])
    refine (sum_le_sum fun k _ => increment hσ k).trans ?_
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    refine (add_le_add hh (mul_le_mul_of_nonneg_right (shell_card h₂.le h₁)
      (by positivity : 0 ≤ (σ^2)⁻¹))).trans_eq ?_
    field_simp
    ring

end Briar
end Moat
