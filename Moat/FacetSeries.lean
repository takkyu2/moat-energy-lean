module

public import Moat.FacetSupport

/-! # Sum the localized normal terms by Cauchy with bounded multiplicity
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

def roots (ψ : Wave (Site L)) (S : Finset (Site L)) (σ p b : ℝ) (g : ℕ) :=
  √(occ ψ (S ∩ part L σ p b g))

theorem square_sum (hp : 0 < p) (ψ : Wave (Site L)) (S : Finset (Site L)) (σ b : ℝ) :
    ∑ g ∈ groups p, roots ψ S σ p b g ^2 ≤ 41*occ ψ S := by
  have h (g : ℕ) : roots ψ S σ p b g ^2 =
      ∑ k ∈ S, if k ∈ part L σ p b g then ‖mode k ψ‖^2 else 0 := by
    rw [roots,sq_sqrt (occ_nonneg ..),occ,←sum_filter,filter_mem_eq_inter]
  simp_rw [h]
  rw [sum_comm,occ,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hp σ b k) (sq_nonneg _)

theorem paired_sum (hp : 0 < p) (ψ : Wave (Site L)) (S T : Finset (Site L)) (σ b : ℝ) :
    ∑ g ∈ groups p, roots ψ T σ p b g * roots ψ S σ p b g ≤
      41*√(occ ψ T)*√(occ ψ S) := by
  have hf := occ_nonneg ψ T
  have hg := occ_nonneg ψ S
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hf,sq_sqrt hg]
  exact (mul_le_mul (square_sum hp ..) (square_sum hp ..)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem single_sum (hp : 0 < p) (hp' : p ≤ 1) (ψ : Wave (Site L))
    (S : Finset (Site L)) (σ b : ℝ) :
    ∑ g ∈ groups p, roots ψ S σ p b g ≤ 3/p*√(occ ψ S) := by
  refine (sum_le_sum fun g _ => sqrt_le_sqrt (occ_mono ψ inter_subset_left)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (group_count hp hp') (sqrt_nonneg _)

def localCost (L N : ℕ) (d a p t : ℝ) :=
  10^32*t*(√t/(p*d^2)*√(volume L) + √d/d^2/√a * √N)

theorem add_bills (hψ : State rep N ψ) (hp : 0 < p) (hp' : p ≤ 1)
    (ht : 0 < t) (σ b d a : ℝ) (S T : Finset (Site L)) :
    ∑ g ∈ groups p, Slant.bill ψ (T ∩ part L σ p b g) d a t * roots ψ S σ p b g ≤
      localCost L N d a p t*√(occ ψ S) := by
  have hh := (paired_sum hp ψ S T σ b).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (occ_le hψ T)) (by norm_num : (0:ℝ) ≤ 41)) (sqrt_nonneg _))
  let A := 10^28*t*(√t/d^2*√𝑉)
  let B := 10^28*t*(√d/d^2/√a)
  have ha : 0 ≤ A := by unfold A;positivity
  have hb : 0 ≤ B := by unfold B;positivity
  refine le_trans (b:= A*(∑ g ∈ groups p, roots ψ S σ p b g) +
      B*(∑ g ∈ groups p, roots ψ T σ p b g * roots ψ S σ p b g)) ?_ ?_
  · rw [mul_sum,mul_sum,←sum_add_distrib]
    refine le_of_eq (sum_congr rfl ?_)
    intro g _
    unfold Slant.bill roots A B
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left (single_sum hp hp' ψ S σ b) ha)
    (mul_le_mul_of_nonneg_left hh hb)).trans ?_
  rw [localCost]
  calc
    _ ≤ (10^4*(A/p) + 10^4*B*√N)*√(occ ψ S) := by
      rw [add_mul]
      apply add_le_add
      · rw [show A*(3/p*√(occ ψ S)) = 3*(A/p)*√(occ ψ S) by ring]
        gcongr
        norm_num
      rw [show B*(41*√N*√(occ ψ S)) = 41*B*√N*√(occ ψ S) by ring]
      gcongr
      norm_num
    _ = _ := by unfold A B;ring

end Facet
end Moat
