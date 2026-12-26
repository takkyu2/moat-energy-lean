module

public import Moat.BristleWeighted

/-! # Transfer of the angular gap to the third leg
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

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}
local notation "𝓢" => source (2*a) (1/a) w d
local notation "𝓤" => Barb.outside x (2*a) (1/a) w d
local notation "𝓗" => rest x a w t b d

def reach (w : ℝ) (p : Site L) := Loom.radius w (p-𝑺)

theorem short (h : Frame x L a w) (p : Site L) : reach w p ≤ 5 := by
  have he := land_mem (p-𝑺)
  have hh : ‖land (p-𝑺)‖ ≤ π := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le.mpr he.1) (abs_le.mpr he.2)
  rw [reach,Loom.radius]
  linarith only [hh,h.high,h.cap 800,pi_lt_four]

theorem axis_add (p q : Site L) : axis (p+q) ≤ axis p + axis q := by
  change |Chords.s (p.2+q.2)| ≤ _
  rw [(trig_sum ..).2]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_comm (axis p)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (c_range _))
    (mul_le_of_le_one_right (abs_nonneg _) (c_range _))

omit [NeZero L] in
theorem axis_gap (hp : axis k = 0) (q : Site L) : axis q ≤ gap q k := by
  have he : Chords.s k.2 = 0 := abs_eq_zero.mp hp
  calc
    _ = |Chords.s q.2 - Chords.s k.2| := by rw [he,sub_zero];rfl
    _ ≤ stepDist q.2 k.2 := le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ gap q k := le_add_of_nonneg_left (step_nonneg ..)

theorem transfer (h : Frame x L a w) (hp : axis p < a) (hq : 𝓕 q) :
    a ≤ axis (𝑺-q-p) := by
  have hu := axis_add (𝑺-q-p) p
  rw [sub_add_cancel] at hu
  have hh := axis_add (𝑺-q) (-𝑺)
  rw [show 𝑺-q + -𝑺 = -q by abel,negative,negative,
    show axis 𝑺 = 0 from tip_jac h.box] at hh
  have ha : 2*a ≤ axis q := hq.1 false
  linarith only [ha,hh,hu,hp]

theorem window (h : Frame x L a w) (hp : axis p < a) (hq : 𝓕 q)
    (hs : 0 < s) (h₁ : height (𝑺-q-p) ≤ s) (h₂ : height p ≤ s) (h₃ : height q ≤ s)
    (hu : 10^46 * (s/axis q) < a) :
    gap (𝑺-q-p) (-q) ≤ 10^46 * (s/axis q) := by
  have hr := h.ap.trans_le (h.selected hq).1
  have he : 𝑺-q-p ∈ PairLog.strip (𝑺+ -q) s s :=
    mem_filter.mpr ⟨mem_univ _,h₁,by rw [show 𝑺+ -q-(𝑺-q-p) = p by abel];exact h₂⟩
  have hd := h.depth (h.selected hq)
  have hv : |Chords.s 𝑺.2| ≤ axis q/4 := by
    change jac false 𝑺 ≤ _
    rw [tip_jac h.box];positivity
  have hz := tip_height h.box
  have ht := PairLog.windows hr hs le_rfl (hz.le.trans hs.le)
    ((height_neg q).le.trans h₃) (hz.le.trans (sq_nonneg _))
    ((height_neg q).le.trans ((h.selected hq).2.trans hd)) hv (negative q) he
  obtain ⟨k,hk,hl⟩ := mem_biUnion.mp ht
  have hw := (mem_filter.mp hl).2
  have hh (hf : axis k = 0) := hu.not_ge (((transfer h hp hq).trans
    (axis_gap hf _)).trans hw)
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · exact False.elim (hh (tip_jac h.box))
  · exact hw
  exact False.elim (hh ((negative 𝑺).trans (tip_jac h.box)))

end Bristle
end Moat
