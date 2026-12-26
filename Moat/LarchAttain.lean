module

public import Moat.LarchBand
public import Moat.LarchValue

/-! # The full second coefficient for the lattice massive two- and three-body problem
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
variable {v ε r₀ : ℝ}
local notation "𝑳" => Plume.norm L (2*a) (1/a) w
local notation "𝑯" => (Plume.norm L (2*a) (1/a) w)⁻¹
local notation "𝑿" => value L x a w t v β Z d
local notation "𝑱" => penalty 𝑺 w (change x a w t v β Z d)
local notation "𝑩" => Plume.base L (2*a) (1/a) w 𝑯 t d v⁻¹
local notation "𝑭₀" => trimer (L:=L) x a w t v β Z d
local notation "𝑮₀" => gain L a w
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A W S R : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem attain (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hu : Tendsto (fun i => X i/A i^8) l (𝓝 0))
    (hv : Tendsto (fun i => budget (A i)^3/log (1/X i)) l (𝓝 0))
    (hr : Tendsto R l (𝓝 0))
    (hw : Tendsto (fun i => |log (1/W i)| * R i) l (𝓝 0))
    (hs : ∀ᶠ i in l, 0 < S i)
    (ht : Tendsto (fun i => S i^2/W i^2/2-log (1/W i)) l (𝓝 0))
    (h : ∀ᶠ i in l, Frame (X i) (P i) (A i) (W i) ∧ A i ≤ R i ∧ 8*A i ≤ R i^2)
    (hz : LogShell.Constants β Z 256) (hp : 0 < v) (hε : 0 < ε) :
    ∃ d, Profile d ∧ ∀ᶠ i in l,
      value (P i) (X i) (A i) (W i) (S i) v β Z d ≤
        S i^4 * W i / phaseI + (ideal v + ε) * (S i^2 * W i^3) ∧
      penalty (Duet.tip (P i)) (W i) (change (X i) (A i) (W i) (S i) v β Z d) ≤
        ε*(S i^2 * W i^3) := by
  have hl := loss_pos hp
  have hi := phaseI_pos
  obtain ⟨d,hd,hd₁,_,he⟩ := produce hx ha hu hv (h.mono fun _ hi => hi.1)
    (timing ht) hz v⁻¹ (show 0 < ε/(2*loss v) by positivity)
  have hc := Plume.coefficient hx (by simpa only [mul_zero] using ha.const_mul 2)
    (open_band ha (h.mono fun _ hi => hi.1)) hr hw hs ht (scale h) hd v⁻¹
  have hj : -Balance.price d / phaseI^2 - contactD / 2 * v⁻¹ < ideal v + ε/2 := by
    apply lt_add_of_le_of_pos _ (half_pos hε)
    exact sub_le_sub (div_le_div_of_nonneg_right (neg_le_neg hd₁) (sq_nonneg _)) le_rfl
  obtain ⟨C,hC⟩ := tame hd
  have hf := eventual_tame hx (h.mono fun _ hi => hi.1.pos) hC
  refine ⟨d,hd,?_⟩
  filter_upwards [h,hs,hf,he,hc.eventually (ge_mem_nhds hj),
    (norm_limit hr h).eventually (le_mem_nhds (half_lt_self hi))] with i h₁ h₂ h₃ h₄ h₅ h₆
  exact upper h₁.1 (hC.mono h₃) hp h₆ h₂ hε h₄ h₅

end Larch
end Moat
