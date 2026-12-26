module

public import Moat.BarbSmall

/-! # Carrier separation and a larger tube for marginal cancellation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bristle
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

def axis (p : Site L) : ℝ := |Chords.s p.2|
def band (x a w : ℝ) (p : Site L) := a ≤ axis p ∧ height p ≤ (1/x)*w
def selected (x a w : ℝ) (L : ℕ) [NeZero L] := univ.filter (band (L:=L) x a w)
def budget (a : ℝ) := 1 + log (1/a)

structure Frame (x : ℝ) (L : ℕ) (a w : ℝ) : Prop extends Scale x L (2*a) (1/a) w where
  box : 4 ∣ L
  lower : 4*x ≤ a
  small : a ≤ 1/8

omit [NeZero L] in
theorem axis_nonneg (p : Site L) : 0 ≤ axis p := abs_nonneg _
omit [NeZero L] in
theorem axis_le (p : Site L) : axis p ≤ 1 := s_range _

theorem negative (p : Site L) : axis (-p) = axis p := Sill.jac_neg false p

variable (h : Frame x L a w)
include h

omit [NeZero L] in
theorem Frame.ap : 0 < a := by linarith only [h.lower,h.pos]

omit [NeZero L] in
theorem Frame.ax : x ≤ a := by linarith only [h.lower,h.pos]

omit [NeZero L] in
theorem Frame.budget : 1 ≤ Bristle.budget a :=
  le_add_of_nonneg_right (log_nonneg ((one_le_div h.ap).mpr (by linarith only [h.small])))

omit [NeZero L] in
theorem Frame.wide (hα : 4*x ≤ δ) : Scale x L δ (1/x) w :=
  { h.toScale with inner := hα,outer := h.outer.trans h.bound,bound := le_rfl }

omit [NeZero L] in
theorem Frame.selected (hp : Far (2*a) (1/a) w p) : band x a w p :=
  ⟨by change a ≤ jac false p; linarith only [hp.1 false,h.ap],
    hp.2.trans (mul_le_mul_of_nonneg_right h.bound h.width.le)⟩

omit [NeZero L] in
theorem Frame.depth (hp : band x a w p) : (1/x)*w ≤ (axis p)^2 :=
  (h.wide h.lower).extent.trans ((h.mono (i:=2)).trans
    (pow_le_pow_left₀ h.pos.le (h.ax.trans hp.1) 2))

theorem Frame.hot (hp : band x a w p) : ¬closeToTip x w (p-𝑺) := by
  intro hj
  have hh := Barb.low h.box h.toScale hj
  rw [add_sub_cancel] at hh
  have ha : a ≤ jac false p := hp.1
  linarith only [ha,hh,h.lower,h.pos]

theorem Frame.scat (hp : band x a w p) : Scatter.Low a ((1/x)*w) p := by
  refine ⟨?_,hp.2⟩
  rw [Scatter.jac,(Atlas.trig (dvd_trans (by decide : 2 ∣ 4) h.box) _).2]
  exact hp.1

theorem Frame.unit : 1 ≤ a*w*L := by
  have hw := h.width
  have hx := h.pos
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have he := h.narrow
  have ht := Atlas.width L
  have hh : x^36 ≤ a := le_trans (by simpa using h.mono (i:=1) (j:=36)) h.ax
  linarith only [mul_le_mul_of_nonneg_right he hl.le,ht,pi_gt_three,
    mul_le_mul_of_nonneg_right hh (mul_nonneg hw.le hl.le)]

end Bristle
end Moat
