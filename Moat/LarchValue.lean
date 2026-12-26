module

public import Moat.LarchArrays
public import Moat.PlumeLimit

/-! # Uniform scaled error around the normalized trimer baseline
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

def loss (v : ℝ) := (2/phaseI)^2*(1+v/2)

theorem loss_pos (hv : 0 < v) : 0 < loss v := by
  have := phaseI_pos
  unfold loss;positivity

theorem value_lower (h : Frame x L a w) (hd : Tame (1/x) d) (hv : 0 < v) :
    𝑩 ≤ 𝑿 := by
  have he := exact_energy (β:=β) (Z:=Z) (t:=t) (A:=𝑮₀) h hd hv rfl
  unfold value pair trimer
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (add_nonneg (TripleSquare.positive _ (kinetic_pos w) _)
      (mul_nonneg (by positivity) (TripleSquare.first_ge _))))

theorem close (h : Frame x L a w) (hd : Tame (1/x) d) (hv : 0 < v)
    (hn : phaseI/2 ≤ 𝑳) (he : 0 ≤ ε)
    (hh : error L x a w t v⁻¹ β Z d ≤ ε*w^3) :
    𝑿 + 𝑱 ≤ 𝑩 + loss v*ε * (t^2*w^3) := by
  have hw := h.width
  refine (energy_bound (t:=t) (β:=β) (Z:=Z) (A:=𝑮₀) h hd hv rfl).trans ?_
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (sq_nonneg _)).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (gain_pos hn).le (gain_bound hn) 2) (sq_nonneg t))
    (by positivity : 0 ≤ (1+v/2)*(ε*w^3))).trans_eq (by rw [loss];ring)

theorem upper (h : Frame x L a w) (hd : Tame (1/x) d) (hv : 0 < v)
    (hn : phaseI/2 ≤ 𝑳) (ht : 0 < t) (he : 0 < ε)
    (hh : error L x a w t v⁻¹ β Z d ≤ ε/(2*loss v)*w^3)
    (hu : Plume.shifted L (2*a) (1/a) w t d v⁻¹ ≤ ideal v + ε/2) :
    𝑿 ≤ t^4*w/phaseI + (ideal v + ε)*(t^2*w^3) ∧ 𝑱 ≤ ε*(t^2*w^3) := by
  have hw := h.width
  have hl := loss_pos hv
  rw [Plume.shifted,div_le_iff₀ (by positivity)] at hu
  have h₀ := close h hd hv hn (by positivity) hh
  rw [show loss v*(ε/(2*loss v)) = ε/2 by field_simp] at h₀
  have h₁ : 0 ≤ 𝑱 := penalty_nonneg hw _
  have h₂ : 𝑩 ≤ 𝑿 := value_lower h hd hv
  have h₃ : 0 < ε*(t^2*w^3) := by positivity
  constructor <;> linarith only [hu,h₀,h₁,h₂,h₃]

end Larch
end Moat
