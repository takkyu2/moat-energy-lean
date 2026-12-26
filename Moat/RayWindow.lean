module

public import Moat.RayFirst

/-! # A uniform average over a small square of allowed momentum displacements
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


def law (Z : Finset (Site L)) (t : Site L) := if t ∈ Z then (Z.card:ℝ)⁻¹ else 0

omit [NeZero L] in
theorem law_nonneg (Z : Finset (Site L)) (t : Site L) : 0 ≤ law Z t := by
  unfold law
  split <;> positivity

theorem law_mass (hz : 0 < (Z.card:ℝ)) : ∑ t, law Z t = 1 := by
  simp only [law,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ hz.ne'

theorem law_sq (hz : 0 < (Z.card:ℝ)) : area (law Z) = (Z.card:ℝ)⁻¹ := by
  simp only [area,law,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

theorem spread (hd : 0 < d) (hd' : d ≤ 1/20) :
    (∑ t, law (part L d) t = 1) ∧
      √(area (law (part L d))) ≤ 32 / (d*L) := by
  have he := (part_bound (L:=L) hd hd').1
  have hv := volume_pos L
  have hp := lt_of_lt_of_le (by positivity) he
  refine ⟨law_mass hp,?_⟩
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [law_sq hp,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [volume] at he
  field_simp
  linarith only [he]

theorem contains (hd : 0 < d) (hd' : d ≤ 1/20) (t : Site L)
    (h : law (part L d) t ≠ 0) : Chords.gap t 0 ≤ d := by
  have hm : t ∈ part L d := by by_contra hn; simp [law,hn] at h
  exact (mem_filter.mp ((part_bound hd hd').2 hm)).2

end Ray
end Moat
