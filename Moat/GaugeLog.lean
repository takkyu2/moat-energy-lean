module

public import Moat.GaugePair

/-! # Uniform logarithmic changes on the mass interval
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

theorem log_slope (hx : 0 < x) (ha : x ≤ a) (hb : x ≤ b) :
    |log a - log b| ≤ |a-b|/x := by
  have hp := hx.trans_le ha
  have hq := hx.trans_le hb
  have hh {v r : ℝ} (hv : x ≤ v) (hr : x ≤ r) : log v - log r ≤ |v-r|/x := by
    have h₁ := hx.trans_le hv
    have h₂ := hx.trans_le hr
    rw [←log_div h₁.ne' h₂.ne']
    refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
    rw [div_sub_one h₂.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) h₂.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hx hr)
  rw [abs_le]
  exact ⟨by linarith only [hh hb ha,show |b-a|/x=|a-b|/x by rw [abs_sub_comm]],hh ha hb⟩

theorem log_size (h : Small x) (ha : x ≤ a) (hb : a ≤ 1/x^3) :
    |log a| ≤ 1/x^3 := by
  have hx := h.pos
  have hp := hx.trans_le ha
  have ht : x^3 ≤ x := by simpa using h.mono (i:=1) (j:=3)
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hu
  have hh := one_div_le_one_div_of_le (pow_pos hx _) (ht.trans ha)
  rw [one_div a] at hh
  exact abs_le.mpr ⟨by linarith only [hh,hu],
    by linarith only [hb,log_le_sub_one_of_pos hp]⟩

theorem log_scale (h : Small x) (ha : x^801 ≤ w) (hb : w ≤ x^800) :
    |4*log (1/w)| ≤ 1/x^2 := by
  have hx := h.pos
  have hw := (pow_pos hx _).trans_le ha
  have hh := log_le_log (pow_pos hx _) ha
  rw [log_pow] at hh
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  have hm := log_nonpos hw.le (hb.trans (h.cap 800))
  rw [one_div w,log_inv,abs_of_nonneg (by linarith only [hm])]
  refine le_trans (b:=3204/x) ?_ ?_
  · rw [div_eq_mul_inv]
    norm_num at hh
    linarith only [hh,he]
  · field_simp
    linarith only [h.size]

theorem mass_bound (h : Small x) (ha : |a| ≤ 2/x) (hc : c ≤ 16) :
    a^2+2*c ≤ 1/x^3 := by
  have hx := h.pos
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hh
  refine le_trans (b:=(2/x)^2+32) (by linarith only [hh,hc]) ?_
  field_simp
  have ht : x^3 ≤ x := by simpa using h.mono (i:=1) (j:=3)
  linarith only [ht,h.size]

theorem Pair.log_mass (h : Pair x c d a b) :
    |log (a^2+2*c)-log (b^2+2*d)| ≤ x^32 := by
  have hx := h.pos
  have hc : x ≤ a^2 + 2*c := by linarith only [h.left,hx,sq_nonneg a]
  have hd : x ≤ b^2 + 2*d := by linarith only [h.right,hx,sq_nonneg b]
  refine (log_slope hx hc hd).trans ?_
  rw [div_le_iff₀ hx,←pow_succ,show (32:ℕ)+1=33 by decide,abs_le]
  constructor <;> linarith only [abs_le.mp h.dt,abs_le.mp h.dc,h.mono (i:=34) (j:=35),
    h.drop (i:=33) (j:=34) (C:=3)]

end Gauge
end Moat
