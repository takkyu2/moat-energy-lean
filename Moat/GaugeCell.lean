module

public import Moat.GaugePair
public import Moat.GaugeChart

/-! # The simultaneous kinetic, pair, and trimer row variables on a grid cell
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

theorem site_j (h : Hit x L α B w e u K) : x ≤ J (momentum K) := by
  change x ≤ jac false K
  linarith only [h.pos,h.inner,h.support.1 false]

theorem cell_pair (h : Hit x L α B w e u K) :
    Pair x (cost (momentum K)) (cost (arc e u.1)) (radialIndex w K) u.2 := by
  have hx := h.pos
  refine ⟨h.toSmall,(site_j h).trans (J_le_cost _),h.lower.trans (J_le_cost _),
    cost_le _,cost_le _,?_,?_⟩
  · rw [←(actual_rep K).mass]
    refine (Drift.cost_lip ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left h.params.move (by norm_num : (0:ℝ) ≤ 16)).trans
      (h.drop (i:=35))
  · have hb : |radialIndex w K+u.2| ≤ 3/x := by
      refine (abs_add_le ..).trans ?_
      linarith only [h.index_range,h.strip,h.bound,show 3/x = 3*(1/x) by ring]
    rw [sq_sub_sq,abs_mul]
    refine (mul_le_mul hb h.index (abs_nonneg _) (by positivity)).trans ?_
    rw [show 3/x*x^36 = 3*x^35 by field_simp]
    exact h.drop

def trim (α B w : ℝ) (f : Site L → ℝ) (K : Site L) : ℝ :=
  if Far α B w K then f K else 0

def pick (α B w : ℝ) (G : Momentum → ℝ → ℝ) (K : Site L) : ℝ :=
  trim α B w (fun P => G (momentum P) (radialIndex w P)) K

omit [NeZero L] in
theorem trim_support (α B w : ℝ) (f : Site L → ℝ) (K : Site L)
    (hk : trim α B w f K ≠ 0) : Far α B w K :=
  by_contra fun hh => hk (ite_eq_right hh)

omit [NeZero L] in
theorem trim_value (hk : Far α B w K) (f : Site L → ℝ) : trim α B w f K = f K :=
  ite_eq_left hk

omit [NeZero L] in
theorem pick_value (hk : Far α B w K) (G : Momentum → ℝ → ℝ) :
    pick α B w G K = G (momentum K) (radialIndex w K) :=
  trim_value hk _

theorem minor_bound (h : Hit x L α B w e u K) (hg : minor G) :
    |G (momentum K) (radialIndex w K)| ≤ 1/x^10 := by
  have hp := cell_pair h
  refine (hg (h.pos.trans_le hp.left) _).trans ?_
  have he : x^10 ≤ x := by simpa using h.mono (i:=1) (j:=10)
  exact one_div_le_one_div_of_le (pow_pos h.pos _) (he.trans hp.den_left)

end Gauge
end Moat
