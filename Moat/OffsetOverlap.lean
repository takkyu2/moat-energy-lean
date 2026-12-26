module

public import Moat.OffsetWaste

/-! # Quantitative suppression of configurations with two endpoint legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

def overlap (w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  2*endpoint w d j * endpoint w d (P-𝑺) / energy w j P

theorem overlap_bound (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) (j P : Site L) :
    |overlap w d j P| ≤ 8*C^4 * high w C j * high w C (P-𝑺) := by
  have h₀ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 8*C^4) (high_pos w C j))
    (high_pos w C (P-𝑺))
  unfold overlap
  by_cases hj : endpoint w d j = 0
  · rw [hj,mul_zero,zero_mul,zero_div,abs_zero];exact h₀
  by_cases hp : endpoint w d (P-𝑺) = 0
  · rw [hp,mul_zero,zero_div,abs_zero];exact h₀
  rw [abs_div,abs_of_pos (end_positive hL h hd hc hj P),abs_mul,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2),high_one h hd hj,high_one h hd hp,mul_one,mul_one,
    div_le_iff₀ (end_positive hL h hd hc hj P)]
  have hc' := zero_le_one.trans hd.one
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd.bound (location w j)) (by norm_num :
    (0:ℝ) ≤ 2)) (hd.bound (location w (P-𝑺))) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (b:=2*C^2 * (4*C^2 * energy w j P)) ?_ (le_of_eq (by ring))
  rw [mul_assoc 2,←sq]
  exact le_mul_of_one_le_right (by positivity) (end_price hL h hd hc hj P)

theorem overlap_sum (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) :
    |avg w (overlap (L:=L) w d)| ≤ 42467328*C^8*w := by
  have hw := h.width
  have hv := volume_pos L
  rw [avg,abs_div,abs_of_pos (by positivity : 0 < w^3*𝑽^2),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun P _ => overlap_bound hL h hd hc j P)).trans ?_)
  have he : (∑ P : Site L, high w C (P-𝑺)) = ∑ P : Site L, high w C P :=
    Fintype.sum_equiv (Equiv.subRight 𝑺) _ _ fun _ => rfl
  simp_rw [←mul_sum,he]
  rw [←sum_mul,←mul_sum,mul_assoc,←sq]
  have hp : 0 ≤ ∑ P : Site L, high w C P := sum_nonneg fun _ _ => high_pos ..
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (high_sum h hd.one) 2)
    (by positivity : 0 ≤ 8*C^4)).trans_eq (by ring)

end Offset
end Moat
