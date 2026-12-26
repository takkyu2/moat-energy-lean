module

public import Moat.GaugeLog
public import Moat.GaugeCell

/-! # Uniform access to the moving finite part for every retained momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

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

def row (w : ℝ) (K : Site L) :=
  TripleSquare.resolvent (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w)) K
def mainTerm (w : ℝ) (q : Momentum) := 4 * log (1/w) / cost q
def finite (q : Momentum) (t : ℝ) := Melt.constantRow q (t^2 + 2*cost q)

theorem site_size (h : Hit x L α B w e u K) : |radialIndex w K| ≤ 2/x := by
  have hx := h.pos
  exact h.index_range.trans (h.bound.trans (div_le_div_of_nonneg_right (by norm_num) hx.le))

omit [NeZero L] in
theorem mass_interval (h : Scale x L α B w) (hc : x ≤ c) (hc' : c ≤ 16) (ha : |a| ≤ 2/x) :
    x^805 ≤ w * √(a^2+2*c) ∧ w * √(a^2+2*c) ≤ x^100 := by
  have hx := h.pos
  have hh : x ≤ √(a^2+2*c) := le_sqrt_of_sq_le (by
    have h₁ : x^2 ≤ x := by simpa using h.mono (i:=1) (j:=2)
    linarith only [h₁,hx,hc,sq_nonneg a])
  have hu : √(a^2+2*c) ≤ 1/x^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(mass_bound h.toSmall ha hc').trans ?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact one_div_le_one_div_of_le (by positivity) h.mono
  constructor
  · refine le_trans ?_ (mul_le_mul h.low hh hx.le h.width.le)
    rw [←pow_succ]
    exact h.mono
  · refine (mul_le_mul h.high hu (sqrt_nonneg _) (pow_nonneg hx.le _)).trans ?_
    rw [show x^800 * (1/x^2) = x^798 by field_simp]
    exact h.mono

theorem moving (hL : 4 ∣ L) (h : Hit x L α B w e u K) :
    |row w K - (mainTerm w (arc e u.1) + finite (arc e u.1) (radialIndex w K))| ≤ x^17 := by
  obtain ⟨ha,hb⟩ := mass_interval h.toScale (cell_pair h).right (cost_le _) (site_size h)
  have hh (q : Momentum) : mainTerm w q = log (1/w) / (π * J q) := by
    unfold mainTerm cost
    rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [hh]
  exact Tiles.mf3 hL h.params h.fine (actual_rep K) h.width (radial_eq_band h.width K)
    h.thin ha hb

theorem main_diff (h : Hit x L α B w e u K) :
    |mainTerm w (momentum K) - mainTerm w (arc e u.1)| ≤ x^30 := by
  have hx := h.pos
  have hp := cell_pair h
  refine (fraction hx hp.left hp.right (4*log (1/w)) (4*log (1/w))).trans ?_
  rw [sub_self,abs_zero,zero_div,zero_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul (log_scale h.toSmall h.low h.high)
    hp.dc (abs_nonneg _) (by positivity)) (sq_nonneg _)).trans ?_
  rw [show 1/x^2 * x^35 / x^2 = x^31 by field_simp]
  exact h.mono

theorem finite_diff (h : Hit x L α B w e u K) :
    |finite (arc e u.1) (radialIndex w K) - finite (arc e u.1) u.2| ≤ x^31 := by
  have hx := h.pos
  have hm : x ≤ 2*π*J (arc e u.1) := h.lower.trans
    (le_mul_of_one_le_left (hx.le.trans h.lower) (by linarith [pi_gt_three]))
  rw [finite,finite,Melt.constantRow,Melt.constantRow,sub_sub_sub_cancel_left,abs_sub_comm,
    ←sub_div,abs_div,abs_of_pos (hx.trans_le hm)]
  refine (div_le_div₀ (pow_nonneg hx.le 32) ?_ hx hm).trans_eq ?_
  · have hp := cell_pair h
    have hp' : Pair x (cost (arc e u.1)) (cost (arc e u.1)) (radialIndex w K) u.2 :=
      ⟨h.toSmall,hp.right,hp.right,hp.cap_right,hp.cap_right,
        by rw [sub_self,abs_zero];positivity,hp.dt⟩
    simpa only [abs_sub_comm] using hp'.log_mass
  · field_simp

end Gauge
end Moat
