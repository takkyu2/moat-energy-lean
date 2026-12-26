module

public import Moat.CrestClose

/-! # Changing the angular width in the Lipschitz envelope
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}

def broad (d t : ℝ) := min (1/1000) (max d (10000*√t))
def stretch (d t r : ℝ) := (broad d t)^2 * (r/d^2)
def gain (d t : ℝ) := factor (broad d t) t

theorem widen (hd' : d ≤ 1/1000) (t : ℝ) : d ≤ broad d t :=
  le_min hd' (le_max_left ..)

theorem upper (d t : ℝ) : broad d t ≤ 1/1000 := min_le_left ..

theorem stretch_pos (d t : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ stretch d t r := by
  unfold stretch;positivity

theorem cap_eq (hd : 0 < d) (hd' : d ≤ 1/1000) (t r : ℝ) :
    cap (broad d t) (stretch d t r) = cap d r := by
  have hb := hd.trans_le (widen hd' t)
  rw [cap,cap,stretch,mul_div_cancel_left₀ _ (by positivity : (broad d t)^2 ≠ 0)]

theorem gain_pos (hd : 0 < d) (hd' : d ≤ 1/1000) (t : ℝ) :
    0 < gain d t := factor_pos (hd.trans_le (widen hd' t)) _

theorem rate_cost (hd : 0 < d) (hd' : d ≤ 1/1000) (u v t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    rate d u v*r ≤ rate (broad d t) u v*stretch d t r := by
  have hb := hd.trans_le (widen hd' t)
  unfold rate stretch span
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (widen hd' t) (abs_nonneg (u-v))) hr]

omit [NeZero L] in
theorem offset (hd : 0 < d) (hd' : d ≤ 1/1000) {r b : ℝ} (hr : 0 ≤ r)
    (hb : |b| ≤ 2) (h : |b| ≤ 32*rate d u v*r)
    (hs : b ≠ 0 → 100000000*t ≤ (broad d t)^2 → Close (broad d t) u v k l) :
    100 * |b| ≤ allowance (broad d t) t (stretch d t r) k l :=
  allowed (hd.trans_le (widen hd' t)) (stretch_pos _ _ hr) le_rfl hb
    (h.trans (by linarith only [rate_cost hd hd' u v t hr])) hs

omit [NeZero L] in
theorem close_le (h : Close d u v k l) (hd : d ≤ D) : Close D u v k l := by
  refine ⟨h.1,?_⟩
  have hh := h.2
  unfold span at *
  linarith only [hh,hd]

end Crest
end Moat
