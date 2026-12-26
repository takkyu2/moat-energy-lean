module

public import Moat.TilesRow
public import Moat.TilesTriple

/-! # The trimer diagonal and bare pair finite parts on the actual momentum grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid Atlas Shear
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {L : ℕ} [NeZero L] {P K : Site L}
local notation "𝑽" => Moat.volume L
open Drift
variable {z : Momentum → ℝ} {w : ℝ}

open TripleSquare

theorem ma2 (h : Params x p q) (hs : Atlas.step L ≤ x^840) (hp : Represents P (Q-p))
    (hw : 0 < w) (ht : t ≠ 0) (ha : x^805 ≤ w * |t|) (hb : w * |t| ≤ x^100) :
    |bare P (w*t) - (log (1/w)/(π*J q) + (R q - log |t|/(π*J q)))| ≤ x^17 := by
  have he := row_bound h hs ha hb (static h.toSmall q _) (fixed_slow h.toSmall)
  have hh : log (1/(w * |t|))/(π*J q) + R q =
      log (1/w)/(π*J q) + (R q - log |t|/(π*J q)) := by
    rw [one_div (w * |t|),one_div w,log_inv,log_inv,log_mul hw.ne' (abs_pos.mpr ht).ne']
    ring
  rw [hh] at he
  rw [bare_eq hp]
  simpa only [row,inverseRow,Drift.denom,mul_pow,sq_abs] using he

theorem mf3 (hL : 4 ∣ L) (h : Params x p q) (hs : Atlas.step L ≤ x^840)
    (hp : Represents P p) (hw : 0 < w) (ht : Duet.band P = w*t) (hw' : w^2 ≤ x^1590)
    (ha : x^805 ≤ w * √(t^2 + 2*cost q)) (hb : w * √(t^2 + 2*cost q) ≤ x^100) :
    |TripleSquare.resolvent (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w)) P -
      Drift.main q w (t^2 + 2*cost q)| ≤ x^17 := by
  have hc : 0 < cost q := mul_pos (by positivity) (h.pos.trans_le h.lower)
  have he := row_bound h hs ha hb (shift_change h ha hw') (angular_slow p q hw')
  have hm : 0 < t^2 + 2*cost q := by positivity
  have hh : Drift.main q w (t^2 + 2*cost q) =
      log (1/(w * √(t^2 + 2*cost q)))/(π*J q) + R q := by
    rw [Drift.main,Melt.constantRow,one_div w,one_div (w * √(t^2 + 2*cost q)),log_inv,log_inv,
      log_mul hw.ne' (sqrt_pos.mpr hm).ne',log_sqrt hm.le]
    ring
  rw [full_eq hL hp w t ht hc,hh]
  exact he

end Tiles
end Moat
