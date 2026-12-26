module

public import Moat.PlateauPacket

/-! # The spatial kernel is real and uniformly summable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)

open Moat.Localized

theorem formula (Z Y W : Finset (Site L)) (x y : Site L) :
    packet (gate Z Y W) x y = brick Z x y ^ 4 * (brick Y x y * kernel W x y) := by
  rw [gate,soften_packet,avg_packet,base_eq]

theorem real_kernel (h : Window s r ε Z) (x y : Site L) :
    conj (packet (gate Z 𝒴 𝒲) x y) = packet (gate Z 𝒴 𝒲) x y := by
  simp only [formula,map_mul,map_pow,brick,map_div₀,Complex.conj_ofReal,map_natCast,
    kernel_real h.frame.admissible.1,kernel_real (disk_reflects L _)]

theorem product_bound (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ)) (W : Finset (Site L))
    (x y : Site L) : 2*frac Y * ‖packet (gate Z Y W) x y‖ ≤
      ‖kernel Y x y‖^2 + ‖kernel W x y‖^2 := by
  rw [formula,norm_mul,norm_pow,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (brick_le hz x y)))
      (mul_nonneg (by norm_num) (frac_pos hy).le)) ?_
  rw [brick_norm,show 2*frac Y * (‖kernel Y x y‖ / frac Y * ‖kernel W x y‖) =
    2 * ‖kernel Y x y‖ * ‖kernel W x y‖ by have := frac_pos hy;field_simp]
  linarith only [sq_nonneg (‖kernel Y x y‖ - ‖kernel W x y‖)]

theorem sum_norm (h : Window s r ε Z) (x : Site L) :
    ∑ y, ‖packet (gate Z 𝒴 𝒲) x y‖ ≤ 2 := by
  have hp := frac_pos h.pos
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) hp)
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) (fun y _ => product_bound h.frame.pos h.pos 𝒲 x y)).trans ?_
  rw [sum_add_distrib]
  change weight (kernel 𝒴 x) + weight (kernel 𝒲 x) ≤ _
  rw [kernel_weight,kernel_weight,frac,←add_div]
  have hv := volume_pos L
  have hc := h.rel.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.small] : 1+ε ≤ 2) (Nat.cast_nonneg _))
  field_simp
  linarith only [hc,h.pos]

end Plateau
end Moat
