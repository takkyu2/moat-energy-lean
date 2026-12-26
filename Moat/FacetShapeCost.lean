module

public import Moat.FacetShape

/-! # Quantitative cost of switching shapes above the low shells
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
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

def changeCost (L N : ℕ) (d h a t : ℝ) :=
  10^30*√t*(a/d^2*√(volume L) + a/h*gain d t*√N/d^2)

theorem change_pos (L N : ℕ) (hd : 0 < d) (hh : 0 < h) (ha : 0 < a) (ht : 0 < t) :
    0 ≤ changeCost L N d h a t := by
  have := gain_good hd t
  unfold changeCost volume
  positivity

theorem shape_normal (hψ : State rep N ψ) (hd : 0 < d) (ht : 0 < t)
    (hh : 0 < h) (ha : 0 < a) (hz : Shape h a Z) (T : Finset (Site L)) :
    2*((100000000000*a/d^2)^2 * (400*t*𝑉*(gain d t)^2))/Z.card * occ ψ T ≤
      (10^30*√t*(a/h*gain d t*√N/d^2))^2 := by
  have hv := volume_pos L
  obtain ⟨_,hy⟩ := hz.cover
  have hx := hy.1
  have hf := gain_good hd t
  refine (mul_le_mul_of_nonneg_left (occ_le hψ T) (by positivity)).trans ?_
  simp only [div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hz.area (Nat.cast_nonneg (α:=ℝ) N),
    show 0 ≤ (Z.card:ℝ)*N by positivity]

theorem shape_comm (_hd : 0 < d) (ht : 0 < t) (hL : 1 ≤ t*L) (ha : 0 < a)
    (hT : T ⊆ shell L t) :
    8*T.card*(100000000000*cap d a)^2 ≤ (10^30*√t*(a/d^2*√𝑉))^2 := by
  have hv := volume_pos L
  refine (comm_cost ht hL hT d a).trans ?_
  have hc := cap_nonneg d ha.le
  have he : cap d a ≤ a/d^2 := min_le_right ..
  gcongr
  norm_num

end Facet
end Moat
