module

public import Moat.OffsetWidth
public import Moat.OffsetDistance

/-! # Exclusion of both false windows using the angular cut on the other leg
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

omit [NeZero L] in
theorem window_radius (h : Scale x L α B w) (hr : x ≤ r) :
    10^46*(depth x w/r) ≤ w/x^7 / 100 := by
  have hx := h.pos
  have hw := h.width
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (depth_pos h).le hx hr) (by positivity : (0:ℝ) ≤ 10^46)).trans ?_
  rw [depth]
  field_simp
  have ht := h.size
  have ht' := pow_le_pow_left₀ hx.le ht 2
  norm_num at ht'
  linarith only [ht']

omit [NeZero L] in
theorem narrow_window (h : Scale x L α B w) : w/x^7/100 < x := by
  have hx := h.pos
  have hh : w/x^7 ≤ x^793 := by
    rw [div_le_iff₀ (by positivity),←pow_add]
    exact h.high
  have he : x^793 ≤ x := by simpa using h.mono (i:=1) (j:=793)
  linarith only [hx,hh,he]

theorem far_window (h : Scale x L α B w) (hl : Far α B w l) (hk : jac false k = 0)
    (hh : gap l k ≤ w/x^7/100) : False := by
  have ht : |Chords.s l.2| ≤ gap l k := by
    have hs : Chords.s k.2 = 0 := abs_eq_zero.mp hk
    calc
      _ = |Chords.s l.2 - Chords.s k.2| := by rw [hs,sub_zero]
      _ ≤ stepDist l.2 k.2 := le_add_of_nonneg_left (abs_nonneg _)
      _ ≤ gap l k := le_add_of_nonneg_left (step_nonneg ..)
  exact (not_le.mpr (narrow_window h)) (((far_jac h hl).trans ht).trans hh)

theorem window_close (h : Scale x L α B w) (hh : gap (other P j) (-P) ≤ w/x^7/100) :
    closeToTip x w j := by
  have hx := h.pos
  have hw := h.width
  rw [closeToTip,location,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
    inv_mul_le_iff₀ hw,←mul_div_assoc,mul_one]
  have hs : Atlas.step L ≤ w/x^7/100 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    have ht : Atlas.step L * 100 * x^7 ≤ 100*x^840 := by
      rw [mul_comm _ (100:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (step_pos _).le
        (h.cap _)).trans h.fine) (by norm_num)
    exact ht.trans ((h.drop (i:=801)).trans h.low)
  linarith only [hs,land_gap j,outgoing_gap P j,hh,div_pos hw (pow_pos hx 7)]

theorem retained_center (hL : 4 ∣ L) (h : Scale x L α B w)
    (hp : Far α B w P) (hl : Far α B w (other P j)) (hk : height (𝑺+j) ≤ depth x w) :
    closeToTip x w j := by
  let r := |Chords.s (-P).2|
  have hr : x ≤ r := far_jac h (far_opp hp)
  have hr' := h.pos.trans_le hr
  have hh : height 𝑺 ≤ depth x w := (tip_height hL).le.trans (depth_pos h).le
  have hd : depth x w ≤ r^2 := far_square h (far_opp hp)
  have ht : |Chords.s 𝑺.2| ≤ r/4 := by
    change jac false 𝑺 ≤ _
    rw [tip_jac hL]
    positivity
  have he : other P j ∈ PairLog.strip (𝑺+ -P) (depth x w) (depth x w) :=
    mem_filter.mpr ⟨mem_univ _,hl.2.trans (depth_lo h),by rw [tip_sum];exact hk⟩
  have hw := PairLog.windows hr' (depth_pos h) le_rfl hh
    ((far_opp hp).2.trans (depth_lo h)) (hh.trans hd) (((far_opp hp).2.trans (depth_lo h)).trans hd)
    ht rfl he
  obtain ⟨k,hk',hv⟩ := mem_biUnion.mp hw
  have hu := (mem_filter.mp hv).2.trans (window_radius h hr)
  simp only [mem_insert,mem_singleton] at hk'
  rcases hk' with rfl|rfl|rfl
  · exact False.elim (far_window h hl (tip_jac hL) hu)
  · exact window_close h hu
  exact False.elim (far_window h hl ((Sill.jac_neg false 𝑺).trans (tip_jac hL)) hu)

end Offset
end Moat
