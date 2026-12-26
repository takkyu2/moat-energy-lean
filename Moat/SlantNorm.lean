module

public import Moat.SlantMotion
public import Moat.PrismCharge

/-! # The normal term gains the square root of the aspect ratio
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Crest
variable {M : Family L (CenterIndex d) (CenterIndex d)}

omit [NeZero L] in
theorem area (hm : FitsWidth L r m) (hn : FitsWidth L a n) (u : ℝ) :
    r*a*𝑉 ≤ 10^22*((box L u m n).card:ℝ) := by
  rw [size u hm.le hn.le,Nat.cast_mul,volume]
  linarith only [mul_le_mul hm.lower hn.lower
    (mul_nonneg hn.pos.le (Nat.cast_nonneg _)) (by positivity)]

theorem normal (hm : FitsWidth L r m) (hn : FitsWidth L a n) (u : ℝ)
    (hd : 0 < d) (ht : 0 < t) (hrt : r ≤ t) (ho : 0 ≤ v) :
    2*((100000000000*r/d^2)^2 * (400*t*𝑉*d))/(box L u m n).card * v ≤
      (10^28*t*(√d/d^2/√a * √v))^2 := by
  have ha := hn.pos
  have hr := hm.pos
  have hc : 0 < ((box L u m n).card:ℝ) := by
    rw [size u hm.le hn.le]
    exact_mod_cast Nat.mul_pos hm.count hn.count
  simp only [div_pow,mul_pow,sq_sqrt hd.le,sq_sqrt ho,sq_sqrt ha.le]
  have he := mul_le_mul hrt (area hm hn u)
    (by have := volume_pos L; positivity) ht.le
  have hh := mul_le_mul_of_nonneg_right he ho
  field_simp
  linarith only [hh,show 0 ≤ t*((box L u m n).card:ℝ)*v by positivity]

theorem diagonal (ht : 0 < t) (hL : 1 ≤ t*L) (hT : T ⊆ shell L t) (hd : 0 < d)
    (hr : 0 < r) (hrt : r ≤ t) :
    8*T.card * (100000000000 * cap d r)^2 ≤
      (10^28*t*(√t/d^2 * √𝑉))^2 := by
  have hv := volume_pos L
  have he : cap d r ≤ t/d^2 := (min_le_right ..).trans
    (div_le_div_of_nonneg_right hrt (sq_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (shell_count ht.le hL hT)
    (by norm_num : (0:ℝ) ≤ 8)) (pow_le_pow_left₀ (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 100000000000) (cap_nonneg d hr.le))
      (mul_le_mul_of_nonneg_left he (by norm_num)) 2) (sq_nonneg _) (by positivity)).trans ?_
  simp only [div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hv.le]
  field_simp
  norm_num

def bill (ψ : Wave (Site L)) (T : Finset (Site L)) (d a t : ℝ) :=
  10^28*t*(√t/d^2 * √𝑉 + √d/d^2/√a * √(occ ψ T))

theorem bill_nonneg (ψ : Wave (Site L)) (T : Finset (Site L)) (d a : ℝ) (ht : 0 < t) :
    0 ≤ bill ψ T d a t := by unfold bill;positivity

end Slant
end Moat
