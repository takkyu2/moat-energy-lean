module

public import Moat.AxialReproduce
public import Moat.AxialDiagonal

/-! # The actual endpoint frame gives a spatial mesh
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

theorem within (h : Frame r Z) (hk : weightFn Z k ≠ 0) : gap k 0 ≤ 7*r := by
  have hi := h.zone 3 k (right_ne_zero_of_mul hk)
  push_cast at hi
  linarith only [hi]

theorem both (h : Frame r Z) (k l : Site L) (hk : weightFn Z k ≠ 0)
    (hl : weightFn Z l ≠ 0) : k+l ∈ disk L (21*r) := by
  have hg := gap_shift k 0 l
  rw [zero_add] at hg
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [hg,within h hk,within h hl,gap_tri (k+l) l 0]⟩

theorem points (h : Frame r Z) (x y z : Site L) :
    window Z x y * window Z x z ≤ frac (disk L (21*r)) * Valve.square (window Z) y z := by
  have he (u : Site L) : window Z u y * window Z u z =
      (volume L)^2 * (‖packet (weightFn Z) u y‖^2 * ‖packet (weightFn Z) u z‖^2) := by
    rw [window,window,mul_mul_mul_comm,sq (volume L)]
  rw [he,Valve.square]
  simp_rw [(kernel h).sym y _,he,←mul_sum]
  rw [mul_left_comm (frac _)]
  exact mul_le_mul_of_nonneg_left (reproduce_sq (both h) x y z) (sq_nonneg _)

theorem coarse (h : Frame r (pieces L r)) :
    r^2/1024 ≤ peak (pieces L r) := by
  refine le_trans ?_ (peak_ge h)
  rw [frac,le_div_iff₀ (volume_pos L),div_mul_eq_mul_div]
  exact (part_bound h.1 h.2.1).1.trans (Nat.cast_le.mpr (card_le_card subset_union_left))

theorem fraction (h : Frame r (pieces L r)) (h₀ : r ≤ 1/42) (hl : 1 ≤ r*L) :
    frac (disk L (21*r)) ≤ 20000000*peak (pieces L r) := by
  have hr := h.1
  have he := disk_card (by positivity : 0 < 21*r) (by linarith) (by linarith : 1 ≤ 21*r*L)
  have hv := volume_pos L
  refine le_trans (show frac (disk L (21*r)) ≤ 36*(21*r)^2 from (div_le_iff₀ hv).mpr he) ?_
  linarith only [coarse h,sq_nonneg r]

theorem mesh (h : Frame r (pieces L r)) (h₀ : r ≤ 1/42) (hl : 1 ≤ r*L) :
    Valve.Mesh (window (pieces L r)) (peak (pieces L r)) 20000000 :=
  ⟨kernel h,(frac_pos h.pos).trans_le (peak_ge h),by norm_num,diagonal h,estimate h,
    fun x y z => (points h x y z).trans (mul_le_mul_of_nonneg_right (fraction h h₀ hl)
      ((kernel h).squared.pos y z))⟩

end Axial
end Moat
