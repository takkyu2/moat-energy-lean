module

public import Moat.OffsetCover
public import Moat.OffsetLoss
public import Moat.OffsetExchange

/-! # Loss due to either outgoing leg failing the tube cutoff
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

def shortfall (α B w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  if Far α B w P ∧ Far α B w (other P j) then 0 else
    (2*(Gauge.zed α B w P+Gauge.zed α B w (other P j))+endpoint w d j)*
      endpoint w d j / energy w j P

theorem missing_major (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) (hj : endpoint w d j ≠ 0)
    (hn : ¬(Far α B w P ∧ Far α B w (other P j))) :
    1/energy w j P ≤ 16*C^2 * (waste α B w P + waste α B w (other P j)) := by
  have he := end_price hL h hd hc hj P
  by_cases hp : Far α B w P
  · have ho : ¬Far α B w (other P j) := fun h' => hn ⟨hp,h'⟩
    refine (radial_major h.width hd.one he (lower_other w j P)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show waste α B w (other P j) = Track.weight w (other P j) from ite_eq_right ho]
    exact le_add_of_nonneg_left (waste_pos ..)
  refine (radial_major h.width hd.one he (energy_lower w j P)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show waste α B w P = Track.weight w P from ite_eq_right hp]
  exact le_add_of_nonneg_right (waste_pos ..)

theorem short_bound (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) (j P : Site L) :
    |shortfall α B w d j P| ≤
      80*C^4 * high w C j * (waste α B w P + waste α B w (other P j)) := by
  have h₀ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 80*C^4) (high_pos w C j))
    (add_nonneg (waste_pos α B w P) (waste_pos α B w (other P j)))
  unfold shortfall
  split
  · rw [abs_zero];exact h₀
  rename_i hn
  by_cases hj : endpoint w d j = 0
  · rw [hj,mul_zero,zero_div,abs_zero];exact h₀
  have hm := mixed_bound (zed_bound h.alpha B w P) (zed_bound h.alpha B w (other P j))
    hd.one (show |endpoint w d j| ≤ C from hd.bound _)
  rw [abs_div,abs_of_pos (end_positive hL h hd hc hj P),div_eq_mul_inv,high_one h hd hj]
  rw [←one_div (energy w j P)]
  exact (mul_le_mul hm (missing_major hL h hd hc hj hn)
    (one_div_nonneg.mpr (e_nonneg ..)) (by positivity)).trans_eq (by ring)

end Offset
end Moat
