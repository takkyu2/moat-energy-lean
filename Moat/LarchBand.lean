module

public import Moat.LarchArrays
public import Moat.PlumeLimit

/-! # Common scale assumptions for the normalized arrays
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
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A W S R : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


omit [l.IsCountablyGenerated] [∀ i, NeZero (P i)] in
theorem scale (h : ∀ᶠ i in l, Frame (X i) (P i) (A i) (W i) ∧
      A i ≤ R i ∧ 8*A i ≤ R i^2) :
    ∀ᶠ i in l, Scale (X i) (P i) (2*A i) (1/A i) (W i) ∧
      4 ∣ P i ∧ 1/(1/A i) ≤ R i ∧ 4*(2*A i) ≤ R i^2 := by
  filter_upwards [h] with i hi
  exact ⟨hi.1.toScale,hi.1.box,by simpa only [one_div,inv_inv] using hi.2.1,
    by linarith only [hi.2.2]⟩

omit [l.IsCountablyGenerated] in
theorem norm_limit (hr : Tendsto R l (𝓝 0))
    (h : ∀ᶠ i in l, Frame (X i) (P i) (A i) (W i) ∧
      A i ≤ R i ∧ 8*A i ≤ R i^2) :
    Tendsto (fun i => Plume.norm (P i) (2*A i) (1/A i) (W i)) l (𝓝 phaseI) :=
  (Plume.rates (S:=fun _ => 1) hr (by simpa only [one_mul] using hr)
    (Eventually.of_forall fun _ => zero_le_one) (scale h)).1

omit [l.IsCountablyGenerated] in
theorem timing (ht : Tendsto (fun i => S i^2/W i^2/2-log (1/W i)) l (𝓝 0)) :
    ∀ᶠ i in l, |(S i/W i)^2/2-log (1/W i)| ≤ 1 := by
  have hl := ht.abs
  rw [abs_zero] at hl
  exact (hl.eventually (ge_mem_nhds zero_lt_one)).mono
    (fun i hi => by rw [div_pow];exact hi)

end Larch
end Moat
