module

public import Moat.LarchBudget

/-! # Approaching the optimal finite part and all trimer constraints simultaneously
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Larch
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
open Bristle
variable {Z : ℝ} {U T : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝑹" => Barb.reference (2*a) (1/a) w d
local notation "𝑷" => Plume.pair (2*a) (1/a) w 1 t
local notation "𝑭" => Plume.force (2*a) (1/a) w 1 1 d
local notation "𝒆" => Feather.row w (Feather.entry x (2*a) (1/a) w d)
local notation "𝒔" => Bristle.sheet x a w t b d
local notation "𝓗" => rest x a w t b d
local notation "𝓠" => probability x a w
local notation "𝑾" => Bristle.star (L:=L) x a w 𝓠 𝓗
local notation "𝑨" => Loom.repair (L:=L) w β Z (𝒆 + 𝒔)
local notation "𝒉" => |(t/w)^2/2-log (1/w)| ≤ 1
local notation "𝑻" => kernel x a w t b β Z d
local notation "𝑼" => repair x a w t b β Z d
local notation "𝑬" => Feather.error L x (2*a) (1/a) w d
local notation "𝑰" => indexCost b C a
local notation "𝑵" => Loom.norm (L:=L) w (𝒆+𝒔)
local notation "𝑪" => TripleSquare.weight 𝑺 (Loom.tariff w)
local notation "𝑮" => TripleSquare.weight 𝑺 𝑫
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A W S R : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


omit [l.IsCountablyGenerated] in
theorem allowance_limit (ha : Tendsto A l (𝓝 0))
    (hu : Tendsto (fun i => X i/A i^8) l (𝓝 0))
    (hv : Tendsto (fun i => budget (A i)^3/log (1/X i)) l (𝓝 0)) (b C Z : ℝ) :
    Tendsto (fun i => allowance (X i) (A i) b C Z) l (𝓝 0) := by
  have he := (((ha.const_mul 48128000).const_mul (221184*C^6)).add
    (hu.const_mul (multiplier Z*shelter b C+10*(500000000*factor b C^2)))).add
    (hv.const_mul (144*(500000000*factor b C^2)))
  simpa only [allowance,mul_zero,add_zero] using he

omit [l.IsCountablyGenerated] [∀ i, NeZero (P i)] in
theorem open_band (ha : Tendsto A l (𝓝 0))
    (h : ∀ᶠ i in l, Frame (X i) (P i) (A i) (W i)) :
    Tendsto (fun i => 1/A i) l atTop := by
  have ht : Tendsto A l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,h.mono fun _ hi => hi.ap⟩
  simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp ht

theorem produce (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hu : Tendsto (fun i => X i/A i^8) l (𝓝 0))
    (hv : Tendsto (fun i => budget (A i)^3/log (1/X i)) l (𝓝 0))
    (h : ∀ᶠ i in l, Frame (X i) (P i) (A i) (W i))
    (ht : ∀ᶠ i in l, |(S i/W i)^2/2-log (1/W i)| ≤ 1)
    (hz : LogShell.Constants β Z 256) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ LZ.B ≤ Balance.price d ∧ Balance.price d < LZ.B + ε ∧
      ∀ᶠ i in l, error (P i) (X i) (A i) (W i) (S i) b β Z d ≤ ε*W i^3 := by
  have hm := multiplier_pos hz.pos
  have hh := h.mono fun _ hi => And.intro hi.toScale hi.box
  obtain ⟨d,hd,hl,hr,he⟩ := Feather.obtain_profile hx
    (by simpa only [mul_zero] using ha.const_mul 2) (open_band ha h) hh
    (show 0 < min ε (ε/(2*multiplier Z)) by positivity)
  refine ⟨d,hd,hl,hr.trans_le (add_le_add le_rfl (min_le_left ..)),?_⟩
  obtain ⟨C,hC⟩ := tame hd
  have hc := eventual_tame hx (h.mono fun _ hi => hi.pos) hC
  have hf := allowance_limit ha hu hv b C Z
  filter_upwards [h,ht,hc,he,hf.eventually (ge_mem_nhds (half_pos hε)),
    hx.eventually (ge_mem_nhds (one_div_pos.mpr hz.pos))] with i hi ht' hc' he' hf' hz'
  have hs := Loom.space hi.toScale hi.box hz ((le_div_iff₀ hi.pos).mpr
    ((mul_comm ..).trans_le ((le_div_iff₀ hz.pos).mp hz')))
  refine (estimate hi hs hC hc' ht').trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg hi.width.le 3))
  have h₀ := (lt_div_iff₀ (by positivity : 0 < 2*multiplier Z)).mp
    (he'.trans_le (min_le_right ..))
  linarith only [h₀,hf']

end Larch
end Moat
