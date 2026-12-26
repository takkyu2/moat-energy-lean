module

public import Moat.LarchAttain

/-! # Subtracting a second resolvent at twice the mass scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β Z₀ C v ε : ℝ} {d : Momentum → ℝ}
    {T U : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓜" => TripleSquare.legs 𝑺 (Tiles.mass w)
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
local notation "𝓕" => Far (2*a) (1/a) w
local notation "𝜺" => endpointAt w d
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝓣" => Larch.trimer (L:=L) x a w t v β Z₀ d
local notation "𝓤" => Larch.change (L:=L) x a w t v β Z₀ d
local notation "𝕄" => TripleSquare.weight 𝑺 (Tiles.mass w)
local notation "𝕲" => TripleSquare.weight 𝑺 𝑫
local notation "𝑨" => Larch.gain L a w
set_option exponentiation.threshold 5000

theorem log_change (hw : 0 < w) {q : Momentum} (hq : 0 < J q) (t : ℝ) :
    Gauge.mainTerm w q + Gauge.finite q t -
      (Gauge.mainTerm (2*w) q + Gauge.finite q (t/2)) ≤ 4/cost q := by
  have hc := hq.trans_le (J_le_cost q)
  have hf : Gauge.finite q t ≤ Gauge.finite q (t/2) := by
    rw [Gauge.finite,Gauge.finite,Melt.constantRow,Melt.constantRow]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by nlinarith only [sq_nonneg t])) (by positivity))
  have hl : log (1/w) - log (1/(2*w)) ≤ 1 := by
    rw [one_div,one_div,log_inv,log_inv,log_mul (by norm_num) hw.ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : Gauge.mainTerm w q - Gauge.mainTerm (2*w) q ≤ 4/cost q := by
    rw [Gauge.mainTerm,Gauge.mainTerm,←sub_div,div_le_div_iff_of_pos_right hc]
    linarith only [hl]
  linarith only [hf,he]

omit [NeZero L] in
theorem double_scale (h : Frame x L a w) (hw : 2*w ≤ x^800) :
    Scale x L (2*a) (1/a) (2*w) :=
  { h.toScale with high := hw,low := h.low.trans (by linarith only [h.width]) }

theorem double_row (h : Frame x L a w) (hw : 2*w ≤ x^800) (hp : 𝓕 p) :
    Gauge.row w p - Gauge.row (2*w) p ≤ 40 / cost (momentum p) := by
  obtain ⟨e,u,hh⟩ := meet h hp
  have hd := double_scale h hw
  let z := arc e u.1
  have hx := h.pos
  have hj : 0 < J z := hx.trans_le hh.lower
  have hc : 0 < cost z := hj.trans_le (J_le_cost z)
  have ht := (div_le_self (abs_nonneg (radialIndex w p))
    (by norm_num : (1:ℝ) ≤ 2)).trans (Gauge.site_size hh)
  have hv : |radialIndex w p / 2| ≤ 2/x := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];exact ht
  obtain ⟨hl,hu⟩ := Gauge.mass_interval hd (Gauge.cell_pair hh).right (cost_le _) hv
  have hb : Duet.band p = (2*w)*(radialIndex w p/2) := by
    rw [radial_eq_band h.width p];ring
  have he := Tiles.mf3 h.box hh.params h.fine (actual_rep p) hd.width hb hd.thin hl hu
  have he' : |Gauge.row (2*w) p - (Gauge.mainTerm (2*w) z +
      Gauge.finite z (radialIndex w p / 2))| ≤ x^17 := by
    rw [Gauge.mainTerm,show cost z = 4*π*J z by rfl,mul_assoc,
      mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact he
  have hc' : 0 < cost (momentum p) := hx.trans_le (Gauge.cell_pair hh).left
  have ha : cost (momentum p) ≤ 2*cost z := by
    have hl : x^35 ≤ x := by simpa using h.mono (i:=1) (j:=35)
    have hu : |cost (momentum p)-cost z| ≤ x^35 := (Gauge.cell_pair hh).dc
    have hv : x ≤ cost z := (Gauge.cell_pair hh).right
    linarith only [hl,(abs_le.mp hu).2,hv]
  have hm : 4/cost z ≤ 8/cost (momentum p) := by
    rw [div_le_div_iff₀ hc hc'];linarith only [ha]
  have hn : 2 ≤ 32/cost (momentum p) := by
    rw [le_div_iff₀ hc'];linarith only [cost_le (momentum p)]
  have h₁ := (abs_le.mp (Gauge.moving h.box hh)).2
  change Gauge.row w p - (Gauge.mainTerm w z + Gauge.finite z (radialIndex w p)) ≤ x^17 at h₁
  rw [show 40/cost (momentum p) = 8/cost (momentum p) + 32/cost (momentum p) by ring]
  linarith only [hm,hn,h₁,(abs_le.mp he').1,log_change h.width hj (radialIndex w p),h.cap 17]

end Pollen
end Moat
