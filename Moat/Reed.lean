module

public import Moat.TwinFar

/-! # Resolving the same total filter at the angular scale of the small arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Reed
open Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Aperture Moat.Cloud Moat.Across Moat.Spectral Moat.Pane
variable {Z Y W : Finset (Site L)} {s ε b a τ β h m w u : ℝ}
    {f g p₀ χ : Site L → ℝ} {N n : ℕ} {ψ : Wave (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i j l : I}
    {U : J → Site L → ℝ}
def back (Z Y W : Finset (Site L)) (g : Site L → ℝ) (i k : Site L) :=
  Cloud.avg Y (Cloud.base W) (k+i) * g k / √(Z.card:ℝ)

theorem layers (Z : Finset (Site L)) (f : Site L → ℝ) (j : ℕ) (k l : Site L) :
    (∑ i, soften Z (Cloud.base Z) j (k-i)*f (l+i)) / Z.card =
      soften Z f (j+1) (k+l) := by
  induction j generalizing k with
  | zero => exact Screen.one_layer Z _ k l
  | succ j ih =>
    change (∑ i, Cloud.avg Z (soften Z (Cloud.base Z) j) (k-i)*f (l+i)) / Z.card =
      Cloud.avg Z (soften Z f (j+1)) (k+l)
    simp only [Cloud.avg,div_mul_eq_mul_div,sum_mul]
    rw [←sum_div,sum_comm,sum_div _ _ (Z.card:ℝ)]
    simp_rw [sub_right_comm k _ _,ih]
    congr 1
    exact sum_congr rfl fun z _ => by rw [sub_add_eq_add_sub]

theorem split (Z Y W : Finset (Site L)) (f g : Site L → ℝ) (k l : Site L) :
    Plateau.gate Z Y W (k+l)*f k*g l =
      ∑ i, Screen.front Z f i k * back Z Y W g i l := by
  unfold Plateau.gate
  rw [←layers Z _ 3]
  simp only [Screen.front,back,div_mul_div_comm,mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [sum_mul,div_mul_eq_mul_div,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem square (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (g : Site L → ℝ) (k : Site L) :
    ∑ i, (back Z Y W g i k)^2 ≤ B*(g k)^2 := by
  simp only [back,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div,←sum_mul]
  rw [div_le_iff₀ hz,mul_right_comm B]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans (le_of_eq (Equiv.sum_comp (Equiv.addLeft k)
    (fun u => (Cloud.avg Y (Cloud.base W) u)^2))) ?_
  exact (Plateau.soft_norm (Y:=W) hy 1).trans hw

theorem area_le (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (g : Site L → ℝ) :
    ∑ i, area (back Z Y W g i) ≤ B*area g := by
  unfold area
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => square hz hy hw _ _

def price (b : ℝ) := 40000*b^2

theorem spread (hz : Frame r (pieces L r)) (hl : 1 ≤ r*L) (hw : r ≤ s)
    (hs : s ≤ b*r) (hs' : s ≤ 1/2) :
    ((disk L s).card:ℝ) ≤ price b*(pieces L r).card := by
  have hp := hz.1
  have hv := volume_pos L
  have he := disk_card (hp.trans_le hw) hs' (hl.trans
    (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg L)))
  have hc : r^2*volume L/1024 ≤ ((pieces L r).card:ℝ) :=
    (part_bound hp hz.2.1).1.trans (Nat.cast_le.mpr (card_le_card subset_union_left))
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp.le.trans hw) hs 2) hv.le
  rw [price]
  linarith only [he,hh,mul_le_mul_of_nonneg_left hc (sq_nonneg b),
    show 0 ≤ b^2*r^2*volume L by positivity]

end Reed
end Moat
