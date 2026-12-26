module

public import Moat.OffsetMixed
public import Moat.PairLogExchange

/-! # Auxiliary radial scales and a lower bound on the number of mesh intervals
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

def depth (x w : ℝ) := w/x^4

theorem enough (h : Scale x L α B w) : 1 ≤ w*L := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have ht : 1/L ≤ Atlas.step L :=
    div_le_div_of_nonneg_right (by linarith [pi_gt_three]) hl.le
  exact (div_le_iff₀ hl).mp (ht.trans (h.fine.trans ((h.mono (i:=801)).trans h.low)))

omit [NeZero L] in
theorem depth_pos (h : Scale x L α B w) : 0 < depth x w := div_pos h.width (pow_pos h.pos _)
omit [NeZero L] in
theorem depth_lo (h : Scale x L α B w) : B*w ≤ depth x w := by
  have hx := h.pos
  rw [depth,mul_comm B,show w/x^4 = w*(1/x^4) by ring]
  exact mul_le_mul_of_nonneg_left (h.bound.trans
    (one_div_le_one_div_of_le (pow_pos hx 4) (by simpa using h.mono (i:=1) (j:=4)))) h.width.le

omit [NeZero L] in
theorem depth_hi (h : Scale x L α B w) : depth x w ≤ x^796 := by
  have hx := h.pos
  rw [depth,div_le_iff₀ (by positivity),←pow_add]
  exact h.high

theorem enough_band (h : Scale x L α B w) : 1 ≤ B*w*L := by
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (by linarith only [h.outer]) (enough h)

omit [NeZero L] in
theorem far_jac (h : Scale x L α B w) (hp : Far α B w P) : x ≤ |Chords.s P.2| := by
  change x ≤ jac false P
  linarith only [hp.1 false,h.inner,h.pos]

theorem height_neg (P : Site L) : height (-P) = height P := by
  change |Duet.band (-P)| = |Duet.band P|
  rw [←(neg_rep (actual_rep P)).band,←(actual_rep P).band]
  simp only [g,Prod.fst_neg,Prod.snd_neg,cos_neg]

theorem tip_height (hL : 4 ∣ L) : height 𝑺 = 0 := by
  change |Duet.band 𝑺| = 0
  rw [←(Tiles.tip hL).band,tip_g,abs_zero]

theorem tip_jac (hL : 4 ∣ L) : jac false 𝑺 = 0 := by
  rw [jac_rep (Tiles.tip hL)]
  simp [Q]

theorem far_opp (hp : Far α B w P) : Far α B w (-P) := by
  exact ⟨fun o => by rw [Sill.jac_neg];exact hp.1 o,by rw [height_neg];exact hp.2⟩

theorem far_square (h : Scale x L α B w) (hp : Far α B w P) :
    depth x w ≤ |Chords.s P.2|^2 :=
  (depth_hi h).trans ((h.mono (i:=2)).trans (pow_le_pow_left₀ h.pos.le (far_jac h hp) 2))

theorem tip_sum (P j : Site L) : 𝑺 + -P - other P j = 𝑺 + j := by unfold other;abel

end Offset
end Moat
